//! Closed, bounded protocol bindings of verified scalar and typed table operations.
//! No user-defined parser, SQL, or arbitrary callback enters this boundary.
use super::*;
pub(crate) mod typed;
use std::collections::{BTreeMap, HashSet};

pub(super) struct WireResponse {
    pub status: u16,
    pub value: Value,
    pub format: WireFormat,
    pub stream: bool,
}

fn invalid(message: impl Into<String>) -> Failure {
    Failure::new(400, "invalid_input", message)
}

fn unique<'a>(headers: &'a [Header], name: &str) -> Result<Option<&'a str>, Failure> {
    let mut found = None;
    for header in headers {
        if header.field.as_str().as_str().eq_ignore_ascii_case(name) {
            if found.is_some() {
                return Err(invalid(format!("duplicate {name} header")));
            }
            found = Some(header.value.as_str());
        }
    }
    Ok(found)
}

fn strict_percent(text: &str) -> Result<(), Failure> {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            if i + 2 >= bytes.len() || !bytes[i + 1].is_ascii_hexdigit() || !bytes[i + 2].is_ascii_hexdigit() {
                return Err(invalid("malformed percent escape"));
            }
            i += 3;
        } else {
            i += 1;
        }
    }
    percent_encoding::percent_decode_str(text)
        .decode_utf8()
        .map_err(|_| invalid("invalid percent-encoded UTF-8"))?;
    Ok(())
}

fn url_pairs(text: &str) -> Result<Vec<(String, String)>, Failure> {
    strict_percent(text)?;
    Ok(url::form_urlencoded::parse(text.as_bytes()).into_owned().collect())
}

fn wire_scalar(text: &str, field: &Field) -> Result<i64, Failure> {
    match &field.kind {
        Kind::Int { min, max } => {
            if text.is_empty()
                || text.starts_with('+')
                || text.len() > 20
                || text.starts_with('0') && text.len() > 1
                || text.starts_with("-0")
                || !text.trim_start_matches('-').bytes().all(|ch| ch.is_ascii_digit())
            {
                return Err(invalid(format!("invalid decimal for {}", field.name)));
            }
            let n = text
                .parse::<i64>()
                .map_err(|_| invalid(format!("invalid decimal for {}", field.name)))?;
            if n < *min || n > *max {
                return Err(invalid(format!("out of range: {}", field.name)));
            }
            Ok(n)
        }
        Kind::Bool => match text {
            "true" => Ok(1),
            "false" => Ok(0),
            _ => Err(invalid(format!("invalid boolean: {}", field.name))),
        },
        Kind::Enum(cases) => cases
            .iter()
            .position(|case| *case == text)
            .map(|index| index as i64)
            .ok_or_else(|| invalid(format!("invalid enum case: {}", field.name))),
        _ => Err(invalid(format!(
            "typed field {} requires schema-directed decoding",
            field.name
        ))),
    }
}

fn parse_pairs(
    pairs: impl IntoIterator<Item = (String, String)>,
    fields: &[Field],
    keyed: bool,
) -> Result<(Option<String>, Vec<i64>), Failure> {
    let mut values = vec![0; fields.len()];
    let mut seen = vec![false; fields.len()];
    let mut key = None;
    for (name, text) in pairs {
        if keyed && name == "key" {
            if key.is_some() {
                return Err(invalid("duplicate key"));
            }
            if text.is_empty() || text.len() > 128 {
                return Err(invalid("key must contain 1 to 128 UTF-8 bytes"));
            }
            key = Some(text);
        } else {
            let index = fields
                .iter()
                .position(|field| field.name == name)
                .ok_or_else(|| invalid(format!("unknown field: {name}")))?;
            if seen[index] {
                return Err(invalid(format!("duplicate field: {name}")));
            }
            values[index] = wire_scalar(&text, &fields[index])?;
            seen[index] = true;
        }
    }
    for (index, field) in fields.iter().enumerate() {
        if !seen[index] {
            return Err(invalid(format!("missing field: {}", field.name)));
        }
    }
    if keyed && key.is_none() {
        return Err(invalid("missing key"));
    }
    Ok((key, values))
}

fn parse_multipart(body: Vec<u8>, boundary: &str) -> Result<Vec<(String, String)>, Failure> {
    if boundary.is_empty() || boundary.len() > 70 || !boundary.bytes().all(|b| b.is_ascii_graphic() && b != b'"') {
        return Err(invalid("invalid multipart boundary"));
    }
    let owned = bytes::Bytes::from(body);
    let input = futures::stream::once(async move { Ok::<_, std::io::Error>(owned) });
    futures::executor::block_on(async {
        let mut multipart = multer::Multipart::new(input, boundary.to_owned());
        let mut pairs = Vec::new();
        while let Some(field) = multipart
            .next_field()
            .await
            .map_err(|_| invalid("malformed multipart frame"))?
        {
            if field.headers().get_all("content-disposition").iter().count() != 1
                || field.headers().get_all("content-type").iter().count() > 1
            {
                return Err(invalid("duplicate or missing multipart part headers"));
            }
            let name = field
                .name()
                .ok_or_else(|| invalid("multipart part missing name"))?
                .to_owned();
            if field.file_name().is_some() {
                return Err(invalid("file part cannot bind a scalar field"));
            }
            if let Some(media) = field.content_type() {
                let mut params = media.params();
                let charset = params.next();
                if !media.essence_str().eq_ignore_ascii_case("text/plain")
                    || charset.is_some_and(|(name, value)| {
                        !name.as_str().eq_ignore_ascii_case("charset") || !value.as_str().eq_ignore_ascii_case("utf-8")
                    })
                    || params.next().is_some()
                {
                    return Err(invalid("multipart scalar part requires UTF-8 text/plain"));
                }
            }
            let data = field.bytes().await.map_err(|_| invalid("malformed multipart part"))?;
            let text = std::str::from_utf8(&data)
                .map_err(|_| invalid("invalid multipart UTF-8"))?
                .to_owned();
            pairs.push((name, text));
        }
        Ok(pairs)
    })
}

fn content_type(headers: &[Header], format: WireFormat) -> Result<Option<String>, Failure> {
    let Some(value) = unique(headers, "Content-Type")? else {
        return Err(Failure::new(415, "unsupported_media_type", "Content-Type required"));
    };
    let parsed: mime::Mime = value.parse().map_err(|_| invalid("malformed Content-Type"))?;
    let mut parameter = None;
    for (name, value) in parsed.params() {
        if parameter.replace((name.as_str(), value.as_str())).is_some() {
            return Err(invalid("duplicate Content-Type parameter"));
        }
    }
    let base = parsed.essence_str();
    match format {
        WireFormat::Json
            if base.eq_ignore_ascii_case("application/json")
                && parameter.is_none_or(|(name, value)| {
                    name.eq_ignore_ascii_case("charset") && value.eq_ignore_ascii_case("utf-8")
                }) =>
        {
            Ok(None)
        }
        WireFormat::Form
            if base.eq_ignore_ascii_case("application/x-www-form-urlencoded")
                && parameter.is_none_or(|(name, value)| {
                    name.eq_ignore_ascii_case("charset") && value.eq_ignore_ascii_case("utf-8")
                }) =>
        {
            Ok(None)
        }
        WireFormat::Cbor if base.eq_ignore_ascii_case("application/cbor") && parameter.is_none() => Ok(None),
        WireFormat::Base64Cbor if base.eq_ignore_ascii_case("application/base64+cbor") && parameter.is_none() => {
            Ok(None)
        }
        WireFormat::Multipart if base.eq_ignore_ascii_case("multipart/form-data") => {
            let (name, value) = parameter.ok_or_else(|| invalid("multipart boundary required"))?;
            if !name.eq_ignore_ascii_case("boundary") {
                return Err(invalid("invalid multipart Content-Type parameter"));
            }
            Ok(Some(value.to_owned()))
        }
        _ => Err(Failure::new(
            415,
            "unsupported_media_type",
            "route requires declared content format",
        )),
    }
}

fn decode_cbor(body: &[u8], fields: &[Field], keyed: bool) -> Result<(Option<String>, Vec<i64>), Failure> {
    let mut decoder = serde_cbor::de::Deserializer::from_slice(body);
    let (key, values) = if keyed {
        let (key, values) = KeyedInput(fields)
            .deserialize(&mut decoder)
            .map_err(|_| invalid("invalid strict CBOR command"))?;
        (Some(key), values)
    } else {
        (
            None,
            Input(fields)
                .deserialize(&mut decoder)
                .map_err(|_| invalid("invalid strict CBOR command"))?,
        )
    };
    decoder.end().map_err(|_| invalid("trailing CBOR value"))?;
    Ok((key, values))
}

fn parsed_body(
    route: &Route,
    fields: &[Field],
    keyed: bool,
    body: Vec<u8>,
    headers: &[Header],
) -> Result<(Option<String>, Vec<i64>), Failure> {
    if body.len() > route.body_limit {
        return Err(Failure::new(413, "body_too_large", "route body limit exceeded"));
    }
    let boundary = content_type(headers, route.format)?;
    match route.format {
        WireFormat::Json => {
            if keyed {
                let (key, values) = decode_keyed(&body, fields)?;
                Ok((Some(key), values))
            } else {
                Ok((None, decode(&body, fields)?))
            }
        }
        WireFormat::Cbor => decode_cbor(&body, fields, keyed),
        WireFormat::Base64Cbor => {
            use base64::Engine;
            let bytes = base64::engine::general_purpose::STANDARD
                .decode(&body)
                .map_err(|_| invalid("noncanonical or invalid Base64"))?;
            if bytes.len() > route.body_limit {
                return Err(Failure::new(413, "body_too_large", "decoded body limit exceeded"));
            }
            decode_cbor(&bytes, fields, keyed)
        }
        WireFormat::Form | WireFormat::Multipart => {
            let pairs = if route.format == WireFormat::Form {
                let text = std::str::from_utf8(&body).map_err(|_| invalid("invalid form UTF-8"))?;
                url_pairs(text)?
            } else {
                parse_multipart(body, boundary.as_deref().expect("checked boundary"))?
            };
            parse_pairs(pairs, fields, keyed)
        }
    }
}

fn selected(headers: &[Header], query: &str, route: &Route) -> Result<(Vec<i64>, Vec<i64>), Failure> {
    let (_, query_values) = parse_pairs(url_pairs(query)?, route.query, false)?;
    let mut header_values = Vec::with_capacity(route.headers.len());
    for field in route.headers {
        let name = format!("X-Ral-{}", field.name);
        let text = unique(headers, &name)?.ok_or_else(|| invalid(format!("missing header: {name}")))?;
        header_values.push(wire_scalar(text, field)?);
    }
    Ok((query_values, header_values))
}

fn accepts(value: &str, media: &str) -> bool {
    value.split(',').any(|item| {
        let mut parts = item.split(';').map(str::trim);
        let Some(selected) = parts.next() else {
            return false;
        };
        if selected != "*/*" && !selected.eq_ignore_ascii_case(media) {
            return false;
        }
        parts.all(|part| {
            let Some(q) = part.strip_prefix("q=") else {
                return false;
            };
            if q == "1" {
                return true;
            }
            if let Some(fraction) = q.strip_prefix("1.") {
                return !fraction.is_empty() && fraction.len() <= 3 && fraction.bytes().all(|digit| digit == b'0');
            }
            let Some(fraction) = q.strip_prefix("0.") else {
                return false;
            };
            !fraction.is_empty()
                && fraction.len() <= 3
                && fraction.bytes().all(|digit| digit.is_ascii_digit())
                && fraction.bytes().any(|digit| digit != b'0')
        })
    })
}

pub(super) fn validate_routes(tables: &[Table], routes: &[Route]) -> Result<(), String> {
    let mut paths = HashSet::new();
    let mut names = HashSet::new();
    for route in routes {
        let table = tables
            .iter()
            .find(|table| table.name == route.table)
            .ok_or("route references missing table")?;
        if tables.iter().any(|table| table.name == format!("v{}", route.version)) {
            return Err("versioned route collides with legacy table name".into());
        }
        if !valid_identifier(route.name)
            || !names.insert(route.name)
            || route.version == 0
            || route.body_limit == 0
            || route.body_limit > BODY_LIMIT
            || !paths.insert((route.version, route.table, route.transition, route.method))
        {
            return Err("invalid or conflicting versioned route descriptor".into());
        }
        let fields: &[Field] = match (route.method, route.transition) {
            ("GET", None) => &[],
            ("POST", None) => table.fields,
            ("POST", Some(name)) => {
                table
                    .transitions
                    .iter()
                    .find(|transition| transition.name == name)
                    .ok_or("route references missing transition")?
                    .params
            }
            _ => return Err("route method does not match table operation".into()),
        };
        if matches!(route.format, WireFormat::Form | WireFormat::Multipart)
            && route
                .transition
                .and_then(|name| table.transitions.iter().find(|t| t.name == name))
                .is_some_and(|t| t.keyed)
            && route.body.iter().any(|field| field.name == "key")
        {
            return Err("keyed form/multipart body field key collides with envelope".into());
        }
        if route.stream && (route.method != "GET" || route.format != WireFormat::Json)
            || route.method == "GET" && (route.format != WireFormat::Json || route.body_limit != BODY_LIMIT)
        {
            return Err("read routes require JSON without request body; stream requires GET".into());
        }
        for field in route.body.iter().chain(route.query).chain(route.headers) {
            let original = fields
                .iter()
                .find(|original| original.name == field.name)
                .ok_or("route has unknown field")?;
            if original.kind != field.kind {
                return Err("route field kind differs from operation".into());
            }
            if route
                .query
                .iter()
                .chain(route.headers)
                .any(|param| param.name == field.name)
                && !matches!(field.kind, Kind::Int { .. } | Kind::Bool | Kind::Enum(_))
            {
                return Err("typed query and header fields require a scalar binding".into());
            }
        }
        if fields.len() != route.body.len() + route.query.len() + route.headers.len() {
            return Err("route does not bind every operation parameter exactly once".into());
        }
        let mut names = HashSet::new();
        for field in route.body.iter().chain(route.query).chain(route.headers) {
            if !names.insert(field.name) {
                return Err("route parameter bound twice".into());
            }
        }
    }
    Ok(())
}

pub(super) fn request_limit(url: &str, method: &Method, routes: &[Route]) -> usize {
    let path = url.split_once('?').map_or(url, |(path, _)| path);
    let mut parts = path.split('/');
    if parts.next() != Some("") {
        return BODY_LIMIT;
    }
    let version = parts
        .next()
        .and_then(|prefix| prefix.strip_prefix('v'))
        .and_then(|n| n.parse::<u32>().ok());
    let table = parts.next();
    let id = parts.next();
    let transition = parts.next();
    if id.is_none() || parts.next().is_some() {
        return BODY_LIMIT;
    }
    routes
        .iter()
        .find(|route| {
            Some(route.version) == version
                && Some(route.table) == table
                && route.transition == transition
                && route.method == method.as_str()
        })
        .map_or(BODY_LIMIT, |route| route.body_limit)
}

pub(super) fn dispatch(
    connection: &mut Option<Connection>,
    schema: &Schema,
    tables: &[Table],
    routes: &[Route],
    method: &Method,
    url: &str,
    body: Vec<u8>,
    headers: &[Header],
    principal: Principal,
    generation: Option<&str>,
    context: Option<observability::TraceContext>,
    db_path: &std::path::Path,
    secret: Option<&secrets::Secret>,
) -> Result<WireResponse, Failure> {
    if body.len() > BODY_LIMIT {
        return Err(Failure::new(413, "body_too_large", "request body exceeds 65536 bytes"));
    }
    let (path, query) = url.split_once('?').unwrap_or((url, ""));
    if !path.starts_with('/') || path.starts_with("//") || path.contains('%') || path.contains('#') {
        return Err(invalid("invalid route path"));
    }
    static BASE: std::sync::LazyLock<url::Url> =
        std::sync::LazyLock::new(|| url::Url::parse("http://localhost/").expect("static URL"));
    let parsed = url::Url::options()
        .base_url(Some(&BASE))
        .parse(url)
        .map_err(|_| invalid("invalid URL"))?;
    if parsed.scheme() != "http"
        || parsed.host_str() != Some("localhost")
        || parsed.path() != path
        || parsed.query().unwrap_or("") != query
        || parsed.fragment().is_some()
    {
        return Err(invalid("ambiguous URL path or query"));
    }
    let mut segments = path.split('/');
    let _root = segments.next();
    let prefix = segments.next().unwrap_or("");
    let table = segments.next();
    let id = segments.next();
    let transition = segments.next();
    let excess = segments.next();
    if prefix.starts_with('v')
        && table.is_some()
        && id.is_some()
        && excess.is_none()
        && !tables.iter().any(|table| table.name == prefix)
    {
        if prefix.as_bytes().get(1).is_some_and(|digit| *digit == b'0')
            || !prefix.as_bytes()[1..].iter().all(u8::is_ascii_digit)
        {
            return Err(invalid("noncanonical route version"));
        }
        let version = prefix[1..]
            .parse::<u32>()
            .map_err(|_| invalid("invalid route version"))?;
        let table = table.expect("checked path");
        let id = id.expect("checked path");
        let method_text = method.as_str();
        let route = routes
            .iter()
            .find(|route| {
                route.version == version
                    && route.table == table
                    && route.transition == transition
                    && route.method == method_text
            })
            .ok_or_else(|| {
                if routes
                    .iter()
                    .any(|route| route.version == version && route.table == table && route.transition == transition)
                {
                    Failure::new(405, "method_not_allowed", "route does not permit this HTTP method")
                } else {
                    Failure::new(404, "not_found", "unknown versioned route")
                }
            })?;
        let accept = unique(headers, "Accept")?.unwrap_or("application/json");
        let format = if route.format == WireFormat::Cbor && accepts(accept, "application/cbor") {
            WireFormat::Cbor
        } else if route.format == WireFormat::Base64Cbor && accepts(accept, "application/base64+cbor") {
            WireFormat::Base64Cbor
        } else if accepts(accept, "application/json") {
            WireFormat::Json
        } else {
            return Err(Failure::new(
                406,
                "not_acceptable",
                "no supported response content type",
            ));
        };
        let target = tables
            .iter()
            .find(|target| target.name == table)
            .ok_or_else(|| Failure::internal("route table missing"))?;
        if protected_table(target) && matches!(&principal, Principal::Anonymous) {
            return Err(Failure::new(401, "unauthorized", "valid bearer credential required"));
        }
        let (query_values, header_values) = selected(headers, query, route)?;
        let (lease, command_body) = if target
            .transitions
            .iter()
            .any(|action| Some(action.name) == route.transition && action.fence.is_some())
        {
            let (lease, command) = coordination::decode_envelope(&body)
                .map_err(|error| Failure::new(400, "invalid_fence", error.to_string()))?;
            (Some(lease), command)
        } else {
            (None, body)
        };
        if typed_table(target) {
            let (status, value) = typed::dispatch(
                connection,
                schema,
                tables,
                target,
                route,
                method,
                id,
                &command_body,
                headers,
                principal,
                generation,
                context,
                lease.as_ref(),
                &query_values,
                &header_values,
            )?;
            return Ok(WireResponse {
                status,
                value,
                format,
                stream: route.stream,
            });
        }
        let (key, body_values) = if method == &Method::Get {
            if !command_body.is_empty() {
                return Err(invalid("GET body is not permitted"));
            }
            (None, Vec::new())
        } else {
            parsed_body(
                route,
                route.body,
                target
                    .transitions
                    .iter()
                    .any(|action| Some(action.name) == route.transition && action.keyed),
                command_body,
                headers,
            )?
        };
        let params: &[Field] = if let Some(name) = transition {
            target
                .transitions
                .iter()
                .find(|action| action.name == name)
                .ok_or_else(|| Failure::internal("route transition missing"))?
                .params
        } else if method == &Method::Get {
            &[]
        } else {
            target.fields
        };
        let mut values = Vec::with_capacity(params.len());
        for field in params {
            let scalar = if let Some(index) = route.body.iter().position(|source| source.name == field.name) {
                body_values[index]
            } else if let Some(index) = route.query.iter().position(|source| source.name == field.name) {
                query_values[index]
            } else if let Some(index) = route.headers.iter().position(|source| source.name == field.name) {
                header_values[index]
            } else {
                return Err(Failure::internal("unbound route parameter"));
            };
            values.push(scalar);
        }
        let legacy = format!(
            "/{table}/{id}{}",
            transition.map(|name| format!("/{name}")).unwrap_or_default()
        );
        // Version-qualified identity makes a new schema version unable to replay old
        // keyed history even if its currently decoded scalar vector happens to agree.
        let identity = transition.and_then(|name| {
            target
                .transitions
                .iter()
                .find(|t| t.name == name && t.keyed)
                .map(|_| format!("v{version}:{}:{name}:{}", route.name, route.schema_id))
        });
        let (status, value) = handle_identity(
            connection,
            schema,
            tables,
            method,
            &legacy,
            b"",
            principal,
            identity.as_deref(),
            if method == &Method::Get {
                None
            } else {
                Some((key, values))
            },
            lease,
            generation,
            context,
        )?;
        return Ok(WireResponse {
            status,
            value,
            format,
            stream: route.stream,
        });
    }
    if !query.is_empty() {
        return Err(invalid("legacy routes do not accept query parameters"));
    }
    let (status, value) = runtime_application::dispatch(
        connection, schema, db_path, method, path, &body, principal, generation, secret, context,
    )?;
    Ok(WireResponse {
        status,
        value,
        format: WireFormat::Json,
        stream: false,
    })
}

/// Canonical scalar JSON is compact UTF-8 with lexicographically sorted member
/// names, integer decimal spellings and no normalization of decoded strings.
pub(super) fn canonical_json(value: &Value) -> Result<Vec<u8>, serde_json::Error> {
    if let Value::Object(fields) = value {
        let sorted: BTreeMap<_, _> = fields.iter().collect();
        serde_json::to_vec(&sorted)
    } else {
        serde_json::to_vec(value)
    }
}

/// Serializes one field at a time rather than allocating the entire HTTP response.
/// All DB reads and authorization have completed before this reader is exposed.
pub(super) struct JsonStream {
    entries: std::collections::btree_map::IntoIter<String, Value>,
    chunk: Vec<u8>,
    offset: usize,
    first: bool,
    closed: bool,
}

impl JsonStream {
    pub(super) fn new(value: Value) -> Self {
        let entries = match value {
            Value::Object(map) => map.into_iter().collect::<BTreeMap<_, _>>().into_iter(),
            _ => unreachable!("typed row"),
        };
        Self {
            entries,
            chunk: b"{".to_vec(),
            offset: 0,
            first: true,
            closed: false,
        }
    }
}

impl Read for JsonStream {
    fn read(&mut self, output: &mut [u8]) -> std::io::Result<usize> {
        if output.is_empty() {
            return Ok(0);
        }
        let mut written = 0;
        loop {
            if self.offset == self.chunk.len() {
                if let Some((name, value)) = self.entries.next() {
                    self.chunk.clear();
                    if !self.first {
                        self.chunk.push(b',');
                    }
                    self.first = false;
                    serde_json::to_writer(&mut self.chunk, &name)
                        .map_err(|error| std::io::Error::new(std::io::ErrorKind::InvalidData, error))?;
                    self.chunk.push(b':');
                    serde_json::to_writer(&mut self.chunk, &value)
                        .map_err(|error| std::io::Error::new(std::io::ErrorKind::InvalidData, error))?;
                } else if !self.closed {
                    self.chunk.clear();
                    self.chunk.push(b'}');
                    self.closed = true;
                } else {
                    return Ok(written);
                }
                self.offset = 0;
            }
            let count = output[written..].len().min(self.chunk.len() - self.offset);
            output[written..written + count].copy_from_slice(&self.chunk[self.offset..self.offset + count]);
            self.offset += count;
            written += count;
            if written == output.len() {
                return Ok(written);
            }
        }
    }
}
