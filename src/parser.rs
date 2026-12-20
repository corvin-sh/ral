use crate::ast::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TokenKind<'a> {
    Word(&'a str),
    Number(&'a str),
    Quoted(&'a str),
    Symbol(&'a str),
    End,
}

#[derive(Clone, Copy, Debug)]
struct Token<'a> {
    kind: TokenKind<'a>,
    line: usize,
}

fn lex(source: &str) -> Result<Vec<Token<'_>>, String> {
    let bytes = source.as_bytes();
    let mut tokens = Vec::new();
    let mut pos = 0;
    let mut line = 1;
    while pos < bytes.len() {
        let start = pos;
        match bytes[pos] {
            b' ' | b'\t' => pos += 1,
            b'\n' => {
                line += 1;
                pos += 1;
            }
            b'\r' => {
                line += 1;
                pos += 1;
                if bytes.get(pos) == Some(&b'\n') {
                    pos += 1;
                }
            }
            b'/' if bytes.get(pos + 1) == Some(&b'/') => {
                pos += 2;
                while pos < bytes.len() && !matches!(bytes[pos], b'\n' | b'\r') {
                    pos += 1;
                }
            }
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                pos += 1;
                while pos < bytes.len() && (bytes[pos].is_ascii_alphanumeric() || bytes[pos] == b'_') {
                    pos += 1;
                }
                tokens.push(Token {
                    kind: TokenKind::Word(&source[start..pos]),
                    line,
                });
            }
            b'0'..=b'9' => {
                pos += 1;
                while pos < bytes.len() && bytes[pos].is_ascii_digit() {
                    pos += 1;
                }
                tokens.push(Token {
                    kind: TokenKind::Number(&source[start..pos]),
                    line,
                });
            }
            b'"' => {
                pos += 1;
                let content = pos;
                let mut escaped = false;
                while pos < bytes.len() {
                    match bytes[pos] {
                        b'\\' if !escaped => escaped = true,
                        b'"' if !escaped => break,
                        b'\n' | b'\r' => return Err(format!("line {line}: newline in quoted literal")),
                        _ => escaped = false,
                    }
                    pos += 1;
                }
                if pos == bytes.len() {
                    return Err(format!("line {line}: unterminated quoted literal"));
                }
                tokens.push(Token {
                    kind: TokenKind::Quoted(&source[content..pos]),
                    line,
                });
                pos += 1;
            }
            b'/' | b'(' | b')' | b'{' | b'}' | b'[' | b']' | b':' | b';' | b',' | b'.' | b'+' | b'-' | b'*' | b'!'
            | b'=' | b'<' | b'>' | b'&' | b'|' => {
                pos += 1;
                let pair = bytes.get(start..start + 2);
                if matches!(
                    pair,
                    Some(b"->" | b"=>" | b"==" | b"!=" | b"<=" | b">=" | b"&&" | b"||")
                ) {
                    pos += 1;
                } else if matches!(bytes[start], b'&' | b'|') {
                    return Err(format!(
                        "line {line}: expected doubled '{}' operator",
                        bytes[start] as char
                    ));
                }
                tokens.push(Token {
                    kind: TokenKind::Symbol(&source[start..pos]),
                    line,
                });
            }
            _ => {
                return Err(format!(
                    "line {line}: unexpected character {:?}",
                    source[start..].chars().next().unwrap()
                ))
            }
        }
    }
    tokens.push(Token {
        kind: TokenKind::End,
        line,
    });
    Ok(tokens)
}

pub(crate) fn reserved(name: &str) -> bool {
    matches!(
        name,
        "type"
            | "enum"
            | "fn"
            | "table"
            | "invariant"
            | "transition"
            | "keyed"
            | "owned"
            | "by"
            | "require"
            | "set"
            | "if"
            | "else"
            | "match"
            | "true"
            | "false"
            | "row"
            | "Int"
            | "Bool"
            | "Option"
            | "Result"
            | "coordinator"
            | "fenced"
            | "stream"
            | "collection"
            | "Seq"
            | "Set"
            | "Map"
            | "transaction"
            | "record"
            | "variant"
            | "ensure"
            | "BigInt"
            | "Decimal"
            | "Text"
            | "Bytes"
            | "Secret"
            | "crypto"
    )
}

fn collection_op(name: &str) -> Option<CollectionOp> {
    Some(match name {
        "add" => CollectionOp::Add,
        "remove" => CollectionOp::Remove,
        "find" => CollectionOp::Find,
        "filter" => CollectionOp::Filter,
        "sort_asc" => CollectionOp::SortAsc,
        "sort_desc" => CollectionOp::SortDesc,
        "group" => CollectionOp::Group,
        "join" => CollectionOp::Join,
        "fold" => CollectionOp::Fold,
        _ => return None,
    })
}

struct Parser<'a> {
    tokens: Vec<Token<'a>>,
    pos: usize,
    row_names: Vec<String>,
    after_rows: Vec<String>,
    shadowed_collections: Vec<CollectionOp>,
}

impl<'a> Parser<'a> {
    fn current(&self) -> Token<'a> {
        self.tokens[self.pos]
    }

    fn at(&self, text: &str) -> bool {
        matches!(self.current().kind, TokenKind::Word(s) | TokenKind::Symbol(s) if s == text)
    }

    fn at_typed(&self, name: &str) -> bool {
        self.at(name)
            && matches!(
                self.tokens.get(self.pos + 1).map(|token| token.kind),
                Some(TokenKind::Symbol("["))
            )
    }

    fn take_typed(&mut self, name: &str) -> bool {
        if !self.at_typed(name) {
            return false;
        }
        self.pos += 1;
        true
    }

    fn collection_call(&self) -> Option<CollectionOp> {
        let TokenKind::Word(name) = self.current().kind else {
            return None;
        };
        let op = collection_op(name)?;
        match self.tokens.get(self.pos + 1).map(|token| token.kind) {
            Some(TokenKind::Symbol("[")) => Some(op),
            Some(TokenKind::Symbol("(")) if !self.shadowed_collections.contains(&op) => Some(op),
            _ => None,
        }
    }

    fn take(&mut self, text: &str) -> bool {
        if self.at(text) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn error(&self, expected: &str) -> String {
        let token = self.current();
        let found = match token.kind {
            TokenKind::Word(s) | TokenKind::Number(s) | TokenKind::Symbol(s) => format!("'{s}'"),
            TokenKind::Quoted(_) => "a quoted literal".to_owned(),
            TokenKind::End => "end of source".to_owned(),
        };
        format!("line {}: expected {expected}, found {found}", token.line)
    }

    fn expect(&mut self, text: &str) -> Result<(), String> {
        if self.take(text) {
            Ok(())
        } else {
            Err(self.error(&format!("'{text}'")))
        }
    }

    fn identifier(&mut self) -> Result<String, String> {
        match self.current().kind {
            TokenKind::Word(name) if !reserved(name) => {
                self.pos += 1;
                Ok(name.to_owned())
            }
            _ => Err(self.error("a non-keyword identifier")),
        }
    }

    fn type_name(&mut self) -> Result<String, String> {
        if self.take("Bool") {
            Ok("Bool".to_owned())
        } else {
            self.identifier()
        }
    }

    fn quoted(&mut self) -> Result<&'a str, String> {
        let TokenKind::Quoted(content) = self.current().kind else {
            return Err(self.error("a quoted literal"));
        };
        self.pos += 1;
        Ok(content)
    }

    fn text_literal(&mut self) -> Result<String, String> {
        let line = self.current().line;
        let content = self.quoted()?;
        let mut result = String::with_capacity(content.len());
        let mut chars = content.chars();
        while let Some(character) = chars.next() {
            if character == '\\' {
                let escaped = chars
                    .next()
                    .ok_or_else(|| format!("line {line}: truncated text escape"))?;
                result.push(match escaped {
                    'n' => '\n',
                    'r' => '\r',
                    't' => '\t',
                    '"' => '"',
                    '\\' => '\\',
                    _ => return Err(format!("line {line}: unsupported text escape")),
                });
            } else {
                result.push(character);
            }
        }
        Ok(result)
    }

    fn byte_literal(&mut self) -> Result<Vec<u8>, String> {
        let line = self.current().line;
        let hex = self.quoted()?;
        if hex.len() % 2 != 0 {
            return Err(format!(
                "line {line}: byte literal requires pairs of hexadecimal digits"
            ));
        }
        hex.as_bytes()
            .chunks_exact(2)
            .map(|pair| {
                let digits =
                    std::str::from_utf8(pair).map_err(|_| format!("line {line}: byte literal requires ASCII hex"))?;
                u8::from_str_radix(digits, 16)
                    .map_err(|_| format!("line {line}: byte literal requires hexadecimal digits"))
            })
            .collect()
    }

    fn integer(&mut self, negative: bool, line: usize) -> Result<i64, String> {
        let TokenKind::Number(digits) = self.current().kind else {
            return Err(self.error("a decimal integer"));
        };
        self.pos += 1;
        let magnitude = digits
            .parse::<u64>()
            .map_err(|_| format!("line {line}: integer literal is outside signed i64 range"))?;
        if negative && magnitude == (1u64 << 63) {
            Ok(i64::MIN)
        } else if magnitude <= i64::MAX as u64 {
            let value = magnitude as i64;
            Ok(if negative { -value } else { value })
        } else {
            Err(format!("line {line}: integer literal is outside signed i64 range"))
        }
    }

    fn endpoint(&mut self) -> Result<i64, String> {
        let line = self.current().line;
        let negative = self.take("-");
        self.integer(negative, line)
    }

    fn params(&mut self) -> Result<Vec<Field>, String> {
        self.expect("(")?;
        let mut params = Vec::new();
        if self.take(")") {
            return Ok(params);
        }
        loop {
            params.push(self.field()?);
            if self.take(")") {
                break;
            }
            self.expect(",")?;
            if self.take(")") {
                break;
            }
        }
        Ok(params)
    }

    fn field(&mut self) -> Result<Field, String> {
        let line = self.current().line;
        let name = self.identifier()?;
        self.expect(":")?;
        let ty = self.type_name()?;
        Ok(Field { name, ty, line })
    }

    fn route(&mut self, line: usize) -> Result<Route, String> {
        let name = self.identifier()?;
        self.expect("{")?;
        self.expect("method")?;
        self.expect(":")?;
        let method = self.identifier()?;
        self.expect(";")?;
        self.expect("table")?;
        self.expect(":")?;
        let table = self.identifier()?;
        self.expect(";")?;
        let transition = if self.take("transition") {
            self.expect(":")?;
            let name = self.identifier()?;
            self.expect(";")?;
            Some(name)
        } else {
            None
        };
        self.expect("version")?;
        self.expect(":")?;
        let version_line = self.current().line;
        let version = self.integer(false, version_line)?;
        let version = u32::try_from(version).map_err(|_| format!("line {version_line}: version exceeds u32"))?;
        self.expect(";")?;
        self.expect("format")?;
        self.expect(":")?;
        let format = self.identifier()?;
        self.expect(";")?;
        let mut body_limit = 65536;
        if self.take("body_limit") {
            self.expect(":")?;
            let limit_line = self.current().line;
            body_limit = usize::try_from(self.integer(false, limit_line)?)
                .map_err(|_| format!("line {limit_line}: body limit exceeds usize"))?;
            self.expect(";")?;
        }
        let mut query = Vec::new();
        let mut headers = Vec::new();
        let mut stream = false;
        while !self.take("}") {
            if self.take("query") {
                query.push(self.field()?);
                self.expect(";")?;
            } else if self.take("header") {
                headers.push(self.field()?);
                self.expect(";")?;
            } else if self.take("stream") {
                self.expect(";")?;
                if stream {
                    return Err(format!("line {line}: duplicate stream declaration"));
                }
                stream = true;
            } else {
                return Err(self.error("query, header, stream or '}'"));
            }
        }
        Ok(Route {
            name,
            method,
            table,
            transition,
            version,
            format,
            body_limit,
            query,
            headers,
            stream,
            line,
        })
    }

    fn named_expr(&mut self, line: usize) -> Result<NamedExpr, String> {
        let name = self.identifier()?;
        self.expect(":")?;
        let expr = self.expression(0)?;
        self.expect(";")?;
        Ok(NamedExpr { name, expr, line })
    }

    fn block_expr(&mut self) -> Result<Expr, String> {
        self.expect("{")?;
        let expr = self.expression(0)?;
        self.expect("}")?;
        Ok(expr)
    }

    fn crypto_expr(&mut self) -> Result<CryptoExpr, String> {
        let line = self.current().line;
        let op = match self.current().kind {
            TokenKind::Word(name) if !reserved(name) => {
                self.pos += 1;
                name.to_owned()
            }
            TokenKind::Number(number) => {
                self.pos += 1;
                number.to_owned()
            }
            _ => return Err(self.error("crypto input, operator secret name, or operation")),
        };
        let mut args = Vec::new();
        if self.take("(") && !self.take(")") {
            loop {
                args.push(self.crypto_expr()?);
                if self.take(")") {
                    break;
                }
                self.expect(",")?;
            }
        }
        Ok(CryptoExpr { op, args, line })
    }

    fn program(&mut self) -> Result<Program, String> {
        let mut program = Program {
            types: Vec::new(),
            functions: Vec::new(),
            tables: Vec::new(),
            queries: Vec::new(),
            coordinators: Vec::new(),
            streams: Vec::new(),
            collections: Vec::new(),
            transactions: Vec::new(),
            routes: Vec::new(),
            clients: Vec::new(),
            queues: Vec::new(),
            jobs: Vec::new(),
            stores: Vec::new(),
            evolutions: Vec::new(),
            retentions: Vec::new(),
            crypto: Vec::new(),
        };
        while self.current().kind != TokenKind::End {
            let line = self.current().line;
            if self.take("type") {
                let name = self.identifier()?;
                self.expect("=")?;
                let shape = if self.take("Int") {
                    self.expect("[")?;
                    let min = self.endpoint()?;
                    self.expect(",")?;
                    let max = self.endpoint()?;
                    self.expect("]")?;
                    TypeShape::Range { min, max }
                } else if self.take("Decimal") {
                    self.expect("[")?;
                    let scale_line = self.current().line;
                    let scale = self.integer(false, scale_line)?;
                    let scale = u8::try_from(scale).map_err(|_| format!("line {scale_line}: invalid decimal scale"))?;
                    self.expect(",")?;
                    let min = self.endpoint()?;
                    self.expect(",")?;
                    let max = self.endpoint()?;
                    self.expect("]")?;
                    TypeShape::Decimal { scale, min, max }
                } else if self.take("BigInt") {
                    self.expect("[")?;
                    let line = self.current().line;
                    let bits = self.integer(false, line)?;
                    let bits = usize::try_from(bits).map_err(|_| format!("line {line}: invalid bigint bit width"))?;
                    self.expect("]")?;
                    TypeShape::BigInt { bits }
                } else if self.take("Text") || self.take("Bytes") {
                    let text = self.tokens[self.pos - 1].kind == TokenKind::Word("Text");
                    self.expect("[")?;
                    let line = self.current().line;
                    let max = self.integer(false, line)?;
                    let max_bytes = usize::try_from(max).map_err(|_| format!("line {line}: invalid byte bound"))?;
                    self.expect("]")?;
                    if text {
                        TypeShape::Text { max_bytes }
                    } else {
                        TypeShape::Bytes { max_bytes }
                    }
                } else if self.take("Secret") {
                    self.expect("[")?;
                    let max_bytes = usize::try_from(self.integer(false, line)?)
                        .map_err(|_| format!("line {line}: invalid secret bound"))?;
                    self.expect("]")?;
                    TypeShape::Secret { max_bytes }
                } else if self.at("Seq") || self.at("Set") || self.at("Map") {
                    let kind = if self.take("Seq") {
                        CollectionKind::Seq
                    } else if self.take("Set") {
                        CollectionKind::Set
                    } else {
                        self.expect("Map")?;
                        CollectionKind::Map
                    };
                    self.expect("[")?;
                    let key = self.type_name()?;
                    let value = if kind == CollectionKind::Map {
                        self.expect(",")?;
                        Some(self.type_name()?)
                    } else {
                        None
                    };
                    self.expect(",")?;
                    let n = self.endpoint()?;
                    self.expect("]")?;
                    let capacity =
                        usize::try_from(n).map_err(|_| format!("line {line}: invalid collection capacity"))?;
                    TypeShape::Collection {
                        kind,
                        key,
                        value,
                        capacity,
                    }
                } else if self.take("Option") {
                    self.expect("[")?;
                    let payload = self.type_name()?;
                    self.expect("]")?;
                    TypeShape::Option(payload)
                } else if self.take("Result") {
                    self.expect("[")?;
                    let ok = self.type_name()?;
                    self.expect(",")?;
                    let err = self.type_name()?;
                    self.expect("]")?;
                    TypeShape::Result { ok, err }
                } else {
                    return Err(self.error("Int, BigInt, Decimal, Text, Bytes, Secret, Option or Result"));
                };
                self.expect(";")?;
                program.types.push(TypeDecl { name, shape, line });
            } else if self.take("enum") {
                let name = self.identifier()?;
                self.expect("{")?;
                let mut cases = Vec::new();
                if !self.take("}") {
                    loop {
                        cases.push(self.identifier()?);
                        if self.take("}") {
                            break;
                        }
                        self.expect(",")?;
                        if self.take("}") {
                            break;
                        }
                    }
                }
                program.types.push(TypeDecl {
                    name,
                    shape: TypeShape::Enum(cases),
                    line,
                });
            } else if self.take("record") {
                let name = self.identifier()?;
                self.expect("{")?;
                let mut fields = Vec::new();
                let mut invariants = Vec::new();
                while !self.take("}") {
                    let line = self.current().line;
                    if self.take("invariant") {
                        invariants.push(self.named_expr(line)?);
                    } else {
                        if !invariants.is_empty() {
                            return Err(format!("line {line}: fields must precede record invariants"));
                        }
                        fields.push(self.field()?);
                        self.expect(";")?;
                    }
                }
                program.types.push(TypeDecl {
                    name,
                    shape: TypeShape::Record { fields, invariants },
                    line,
                });
            } else if self.take("variant") {
                let name = self.identifier()?;
                self.expect("{")?;
                let mut cases = Vec::new();
                if !self.take("}") {
                    loop {
                        let case_line = self.current().line;
                        let case = self.identifier()?;
                        let payload = if self.take("(") {
                            let ty = self.type_name()?;
                            self.expect(")")?;
                            Some(ty)
                        } else {
                            None
                        };
                        cases.push(VariantCase {
                            name: case,
                            payload,
                            line: case_line,
                        });
                        if self.take("}") {
                            break;
                        }
                        self.expect(",")?;
                        if self.take("}") {
                            break;
                        }
                    }
                }
                program.types.push(TypeDecl {
                    name,
                    shape: TypeShape::Variant(cases),
                    line,
                });
            } else if self.take("stream") {
                let name = self.identifier()?;
                self.expect("[")?;
                let capacity = self.endpoint()?;
                self.expect("]")?;
                let steps = if self.take("{") {
                    let mut steps = Vec::new();
                    while !self.take("}") {
                        let step_line = self.current().line;
                        let kind = if self.take("borrow") {
                            self.expect("transfer")?;
                            self.expect("as")?;
                            self.expect("view")?;
                            StreamStepKind::Borrow
                        } else if self.take("release") {
                            self.expect("view")?;
                            StreamStepKind::Release
                        } else if self.take("move") {
                            self.expect("transfer")?;
                            self.expect("to")?;
                            self.expect("worker")?;
                            StreamStepKind::Move
                        } else if self.take("finish") {
                            self.expect("worker")?;
                            StreamStepKind::Finish
                        } else if self.take("cancel") {
                            self.expect("worker")?;
                            StreamStepKind::Cancel
                        } else if self.take("close") {
                            self.expect("transfer")?;
                            StreamStepKind::Close
                        } else {
                            return Err(self.error("borrow/release/move/finish/cancel/close in a stream scope"));
                        };
                        self.expect(";")?;
                        steps.push(StreamStep { kind, line: step_line });
                    }
                    steps
                } else {
                    self.expect(";")?;
                    vec![
                        StreamStep {
                            kind: StreamStepKind::Move,
                            line,
                        },
                        StreamStep {
                            kind: StreamStepKind::Finish,
                            line,
                        },
                    ]
                };
                if !(1..=65_536).contains(&capacity) {
                    return Err(format!("line {line}: stream buffer capacity must be 1..65536 bytes"));
                }
                program.streams.push(StreamDecl {
                    name,
                    capacity: capacity as usize,
                    steps,
                    line,
                });
            } else if self.take("collection") {
                program.collections.push(self.collection(line)?);
            } else if self.take("crypto") {
                let name = self.identifier()?;
                let params = self.params()?;
                self.expect("->")?;
                let result = self.type_name()?;
                self.expect("{")?;
                let mut roles = Vec::new();
                while self.take("permit") {
                    self.expect("write")?;
                    self.expect("role")?;
                    roles.push(self.integer(false, line)?);
                    self.expect(";")?;
                }
                let body = self.crypto_expr()?;
                self.expect("}")?;
                program.crypto.push(CryptoDecl {
                    name,
                    roles,
                    params,
                    result,
                    body,
                    line,
                });
            } else if self.take("fn") {
                let name = self.identifier()?;
                let params = self.params()?;
                self.expect("->")?;
                let result = self.type_name()?;
                self.expect("{")?;
                let mut requires = Vec::new();
                let mut ensures = Vec::new();
                while self.at("require") || self.at("ensure") {
                    let line = self.current().line;
                    if self.take("require") {
                        if !ensures.is_empty() {
                            return Err(format!("line {line}: requires must precede ensures"));
                        }
                        requires.push(self.named_expr(line)?);
                    } else {
                        self.expect("ensure")?;
                        ensures.push(self.named_expr(line)?);
                    }
                }
                let body = self.expression(0)?;
                self.expect("}")?;
                program.functions.push(Function {
                    name,
                    params,
                    result,
                    requires,
                    ensures,
                    body,
                    line,
                });
            } else if self.take("object_store") {
                let name = self.identifier()?;
                self.expect("(")?;
                let max_bytes = self.endpoint()?;
                self.expect(",")?;
                let quota_bytes = self.endpoint()?;
                self.expect(")")?;
                self.expect("{")?;
                let mut read_roles = Vec::new();
                let mut write_roles = Vec::new();
                while !self.take("}") {
                    self.expect("permit")?;
                    let roles = if self.take("read") {
                        &mut read_roles
                    } else if self.take("write") {
                        &mut write_roles
                    } else {
                        return Err(self.error("read or write"));
                    };
                    self.expect("role")?;
                    roles.push(self.endpoint()?);
                    self.expect(";")?;
                }
                program.stores.push(ObjectStore {
                    name,
                    max_bytes,
                    quota_bytes,
                    read_roles,
                    write_roles,
                    line,
                });
            } else if self.take("table") {
                program.tables.push(self.table(line)?);
            } else if self.take("query") {
                program.queries.push(self.declared_query(line)?);
            } else if self.take("route") {
                program.routes.push(self.route(line)?);
            } else if self.take("transaction") {
                program.transactions.push(self.multi_transition(line, false)?);
            } else if self.take("keyed") {
                self.expect("transaction")?;
                program.transactions.push(self.multi_transition(line, true)?);
            } else if self.take("evolve") {
                let table = self.identifier()?;
                self.expect("{")?;
                self.expect("previous")?;
                self.expect("{")?;
                let mut previous = Vec::new();
                let mut previous_owner = None;
                let mut previous_tenant = None;
                let mut previous_policies = Vec::new();
                let mut previous_uniques = Vec::new();
                let mut previous_indexes = Vec::new();
                let mut previous_foreign_keys = Vec::new();
                let mut previous_version = None;
                while !self.take("}") {
                    let old_line = self.current().line;
                    if self.take("owned") {
                        self.expect("by")?;
                        if previous_owner.replace(self.identifier()?).is_some() {
                            return Err(format!("line {old_line}: duplicate previous ownership declaration"));
                        }
                        self.expect(";")?;
                    } else if self.take("tenant") {
                        self.expect("by")?;
                        if previous_tenant.replace(self.identifier()?).is_some() {
                            return Err(format!("line {old_line}: duplicate previous tenant declaration"));
                        }
                        self.expect(";")?;
                    } else if self.take("permit") {
                        let action = if self.take("read") {
                            "read"
                        } else if self.take("write") {
                            "write"
                        } else {
                            return Err(self.error("read or write"));
                        };
                        self.expect("role")?;
                        let role = self.endpoint()?;
                        let attribute = if self.take("when") {
                            let field = self.identifier()?;
                            self.expect("=")?;
                            Some((field, self.endpoint()?))
                        } else {
                            None
                        };
                        self.expect(";")?;
                        previous_policies.push(AccessRule {
                            action: action.to_owned(),
                            role,
                            attribute,
                            line: old_line,
                        });
                    } else if self.take("version") {
                        let version = self.endpoint()?;
                        if previous_version.replace(version).is_some() || !(0..=i32::MAX as i64).contains(&version) {
                            return Err(format!("line {old_line}: invalid or duplicate previous version"));
                        }
                        self.expect(";")?;
                    } else if self.take("unique") {
                        previous_uniques.push(self.column_names()?);
                        self.expect(";")?;
                    } else if self.take("index") {
                        previous_indexes.push(self.column_names()?);
                        self.expect(";")?;
                    } else if self.take("foreign") {
                        let fields = self.column_names()?;
                        self.expect("references")?;
                        let target = self.identifier()?;
                        let target_fields = self.column_names()?;
                        self.expect(";")?;
                        previous_foreign_keys.push(ForeignKey {
                            fields,
                            target,
                            target_fields,
                            line: old_line,
                        });
                    } else {
                        previous.push(self.field()?);
                        self.expect(";")?;
                    }
                }
                let mut mappings = Vec::new();
                while !self.take("}") {
                    let mapping_line = self.current().line;
                    let cases = if self.take("map") {
                        None
                    } else {
                        self.expect("convert")?;
                        Some(Vec::new())
                    };
                    let target = self.identifier()?;
                    self.expect("from")?;
                    let source = self.identifier()?;
                    let cases = if let Some(mut cases) = cases {
                        self.expect("{")?;
                        while !self.take("}") {
                            let before = self.identifier()?;
                            self.expect("=>")?;
                            let after = self.identifier()?;
                            cases.push((before, after));
                            if !self.at("}") {
                                self.expect(",")?;
                            }
                        }
                        Some(cases)
                    } else {
                        None
                    };
                    self.expect(";")?;
                    mappings.push(MigrationMapping {
                        target,
                        source,
                        cases,
                        line: mapping_line,
                    });
                }
                program.evolutions.push(Evolution {
                    table,
                    previous,
                    previous_owner,
                    previous_tenant,
                    previous_policies,
                    previous_uniques,
                    previous_indexes,
                    previous_foreign_keys,
                    previous_version,
                    mappings,
                    line,
                });
            } else if self.take("retention") {
                let table = self.identifier()?;
                self.expect("{")?;
                self.expect("expires")?;
                let expires = self.identifier()?;
                self.expect(";")?;
                self.expect("hold")?;
                let hold = self.identifier()?;
                self.expect(";")?;
                self.expect("}")?;
                program.retentions.push(Retention {
                    table,
                    expires,
                    hold,
                    line,
                });
            } else if self.take("queue") {
                program.queues.push(self.queue(line)?);
            } else if self.take("job") {
                program.jobs.push(self.job(line)?);
            } else if self.take("client") {
                program.clients.push(self.client(line)?);
            } else if self.take("coordinator") {
                let name = self.identifier()?;
                self.expect("{")?;
                let mut allowed_roles = Vec::new();
                while self.take("permit") {
                    self.expect("role")?;
                    let role_line = self.current().line;
                    let role = self.integer(false, role_line)?;
                    self.expect(";")?;
                    allowed_roles.push(role);
                }
                self.expect("}")?;
                program.coordinators.push(Coordinator {
                    name,
                    allowed_roles,
                    line,
                });
            } else {
                return Err(self.error("a type, enum, fn, table, route, transaction or resource declaration"));
            }
        }
        Ok(program)
    }

    fn collection(&mut self, line: usize) -> Result<CollectionDecl, String> {
        let name = self.identifier()?;
        self.expect(":")?;
        let kind = if self.take("Seq") {
            CollectionKind::Seq
        } else if self.take("Set") {
            CollectionKind::Set
        } else if self.take("Map") {
            CollectionKind::Map
        } else {
            return Err(self.error("Seq, Set or Map"));
        };
        self.expect("[")?;
        let key = self.type_name()?;
        let value = if kind == CollectionKind::Map {
            self.expect(",")?;
            Some(self.type_name()?)
        } else {
            None
        };
        self.expect(",")?;
        let capacity = self.endpoint()?;
        self.expect("]")?;
        self.expect("=")?;
        let operation = match self.current().kind {
            TokenKind::Word(op) => {
                self.pos += 1;
                op
            }
            _ => return Err(self.error("collection operation")),
        };
        let op = match operation {
            "add" => CollectionOp::Add,
            "remove" => CollectionOp::Remove,
            "find" => CollectionOp::Find,
            "filter" => CollectionOp::Filter,
            "sort" => {
                self.expect("(")?;
                let order = self.identifier()?;
                self.expect(")")?;
                let op = match order.as_str() {
                    "asc" => CollectionOp::SortAsc,
                    "desc" => CollectionOp::SortDesc,
                    _ => return Err(format!("line {line}: sort requires explicit asc or desc order")),
                };
                self.expect(";")?;
                if !(1..=4096).contains(&capacity) {
                    return Err(format!("line {line}: collection capacity must be 1..4096 elements"));
                }
                return Ok(CollectionDecl {
                    name,
                    kind,
                    key,
                    value,
                    capacity: capacity as usize,
                    op,
                    args: Vec::new(),
                    line,
                });
            }
            "group" => CollectionOp::Group,
            "join" => CollectionOp::Join,
            "fold" => CollectionOp::Fold,
            _ => return Err(format!("line {line}: unknown closed collection operation {operation}")),
        };
        let mut args = Vec::new();
        if self.take("(") && !self.take(")") {
            loop {
                args.push(self.endpoint()?);
                if self.take(")") {
                    break;
                }
                self.expect(",")?;
            }
        }
        self.expect(";")?;
        if !(1..=4096).contains(&capacity) {
            return Err(format!("line {line}: collection capacity must be 1..4096 elements"));
        }
        Ok(CollectionDecl {
            name,
            kind,
            key,
            value,
            capacity: capacity as usize,
            op,
            args,
            line,
        })
    }

    fn effect_name(&mut self) -> Result<(String, String), String> {
        let table = self.identifier()?;
        self.expect(".")?;
        Ok((table, self.identifier()?))
    }

    fn queue(&mut self, line: usize) -> Result<Queue, String> {
        let name = self.identifier()?;
        self.expect("{")?;
        self.expect("message")?;
        self.expect(":")?;
        let message = self.type_name()?;
        self.expect(";")?;
        self.expect("version")?;
        let version = self.endpoint()?;
        self.expect(";")?;
        self.expect("attempts")?;
        let attempts = self.endpoint()?;
        self.expect(";")?;
        self.expect("effect")?;
        let (table, effect) = self.effect_name()?;
        self.expect(";")?;
        self.expect("}")?;
        Ok(Queue {
            name,
            message,
            version,
            attempts,
            table,
            effect,
            line,
        })
    }

    fn job(&mut self, line: usize) -> Result<Job, String> {
        let name = self.identifier()?;
        self.expect("{")?;
        self.expect("checkpoint")?;
        self.expect(":")?;
        let checkpoint = self.type_name()?;
        self.expect(";")?;
        self.expect("attempts")?;
        let attempts = self.endpoint()?;
        self.expect(";")?;
        let period_ms = if self.take("period_ms") {
            let value = self.endpoint()?;
            self.expect(";")?;
            Some(value)
        } else {
            None
        };
        self.expect("effect")?;
        let (table, effect) = self.effect_name()?;
        self.expect(";")?;
        let compensate = if self.take("compensate") {
            let (compensation_table, transition) = self.effect_name()?;
            if compensation_table != table {
                return Err(format!(
                    "line {line}: compensation must target the same table as effect"
                ));
            }
            self.expect(";")?;
            Some(transition)
        } else {
            None
        };
        self.expect("}")?;
        Ok(Job {
            name,
            checkpoint,
            attempts,
            period_ms,
            table,
            effect,
            compensate,
            line,
        })
    }

    fn client(&mut self, line: usize) -> Result<HttpClient, String> {
        let name = self.identifier()?;
        self.expect("{")?;
        self.expect("host")?;
        self.expect(":")?;
        let mut host = self.identifier()?;
        while self.take(".") {
            host.push('.');
            host.push_str(&self.identifier()?);
        }
        self.expect(";")?;
        self.expect("port")?;
        self.expect(":")?;
        let port_line = self.current().line;
        let port = u16::try_from(self.integer(false, port_line)?)
            .map_err(|_| format!("line {port_line}: invalid HTTP destination port"))?;
        self.expect(";")?;
        let timeout_ms = if self.take("timeout") {
            self.expect(":")?;
            let timeout_line = self.current().line;
            let milliseconds = self.integer(false, timeout_line)? as u64;
            self.expect(";")?;
            milliseconds
        } else {
            5_000
        };
        self.expect("tls")?;
        self.expect(":")?;
        let tls = if self.take("true") {
            true
        } else if self.take("false") {
            false
        } else {
            return Err(self.error("true or false"));
        };
        self.expect(";")?;
        self.expect("path")?;
        self.expect(":")?;
        self.expect("/")?;
        let mut path = String::from("/");
        if !self.at(";") {
            path.push_str(&self.identifier()?);
            while self.take("/") {
                path.push('/');
                path.push_str(&self.identifier()?);
            }
        }
        self.expect(";")?;
        self.expect("method")?;
        self.expect(":")?;
        let method = if self.take("GET") {
            "GET"
        } else if self.take("POST") {
            "POST"
        } else {
            return Err(self.error("GET or POST"));
        }
        .to_owned();
        self.expect(";")?;
        let readiness_path = if self.take("ready") {
            self.expect(":")?;
            self.expect("/")?;
            let mut ready = String::from("/");
            if !self.at(";") {
                ready.push_str(&self.identifier()?);
                while self.take("/") {
                    ready.push('/');
                    ready.push_str(&self.identifier()?);
                }
            }
            self.expect(";")?;
            Some(ready)
        } else {
            None
        };
        self.expect("request")?;
        self.expect("{")?;
        let mut request = Vec::new();
        while !self.take("}") {
            request.push(self.field()?);
            self.expect(";")?;
        }
        self.expect("response")?;
        self.expect("{")?;
        let mut response = Vec::new();
        while !self.take("}") {
            response.push(self.field()?);
            self.expect(";")?;
        }
        let mut allowed_roles = Vec::new();
        while self.take("permit") {
            self.expect("role")?;
            let role_line = self.current().line;
            let role = self.integer(false, role_line)?;
            self.expect(";")?;
            allowed_roles.push(role);
        }
        self.expect("}")?;
        Ok(HttpClient {
            name,
            host,
            port,
            timeout_ms,
            tls,
            path,
            method,
            readiness_path,
            request,
            response,
            allowed_roles,
            line,
        })
    }

    fn table(&mut self, line: usize) -> Result<Table, String> {
        let name = self.identifier()?;
        self.expect("{")?;
        let mut table = Table {
            name,
            fields: Vec::new(),
            owner: None,
            tenant: None,
            policies: Vec::new(),
            version: None,
            uniques: Vec::new(),
            indexes: Vec::new(),
            foreign_keys: Vec::new(),
            audit: false,
            observe: false,
            invariants: Vec::new(),
            transitions: Vec::new(),
            line,
        };
        while !self.take("}") {
            let line = self.current().line;
            if self.take("audit") {
                if table.audit {
                    return Err(format!("line {line}: duplicate audit declaration"));
                }
                table.audit = true;
                self.expect(";")?;
                continue;
            }
            if self.take("observe") {
                if table.observe {
                    return Err(format!("line {line}: duplicate observe declaration"));
                }
                table.observe = true;
                self.expect(";")?;
                continue;
            }
            if self.take("owned") {
                if table.owner.is_some() {
                    return Err(format!("line {line}: duplicate ownership declaration"));
                }
                self.expect("by")?;
                table.owner = Some(self.identifier()?);
                self.expect(";")?;
            } else if self.take("tenant") {
                if table.tenant.is_some() {
                    return Err(format!("line {line}: duplicate tenant declaration"));
                }
                self.expect("by")?;
                table.tenant = Some(self.identifier()?);
                self.expect(";")?;
            } else if self.take("permit") {
                let action = if self.take("read") {
                    "read"
                } else if self.take("write") {
                    "write"
                } else {
                    return Err(self.error("read or write"));
                };
                self.expect("role")?;
                let role = self.endpoint()?;
                let attribute = if self.take("when") {
                    let field = self.identifier()?;
                    self.expect("=")?;
                    Some((field, self.endpoint()?))
                } else {
                    None
                };
                self.expect(";")?;
                table.policies.push(AccessRule {
                    action: action.to_owned(),
                    role,
                    attribute,
                    line,
                });
            } else if self.take("version") {
                if table.version.is_some() {
                    return Err(format!("line {line}: duplicate schema version"));
                }
                let version = self.endpoint()?;
                if !(0..=i32::MAX as i64).contains(&version) {
                    return Err(format!("line {line}: SQLite schema version must be 0..2147483647"));
                }
                table.version = Some(version);
                self.expect(";")?;
            } else if self.take("unique") {
                table.uniques.push(self.column_names()?);
                self.expect(";")?;
            } else if self.take("index") {
                table.indexes.push(self.column_names()?);
                self.expect(";")?;
            } else if self.take("foreign") {
                let fields = self.column_names()?;
                self.expect("references")?;
                let target = self.identifier()?;
                let target_fields = self.column_names()?;
                self.expect(";")?;
                table.foreign_keys.push(ForeignKey {
                    fields,
                    target,
                    target_fields,
                    line,
                });
            } else if self.take("invariant") {
                table.invariants.push(self.named_expr(line)?);
            } else if self.take("transition") {
                table.transitions.push(self.transition(line, false, None)?);
            } else if self.take("keyed") {
                self.expect("transition")?;
                table.transitions.push(self.transition(line, true, None)?);
            } else if self.take("fenced") {
                let fence = self.identifier()?;
                let keyed = self.take("keyed");
                self.expect("transition")?;
                table.transitions.push(self.transition(line, keyed, Some(fence))?);
            } else {
                table.fields.push(self.field()?);
                self.expect(";")?;
            }
        }
        Ok(table)
    }

    fn column_names(&mut self) -> Result<Vec<String>, String> {
        self.expect("(")?;
        let mut names = vec![self.identifier()?];
        while self.take(",") {
            names.push(self.identifier()?);
        }
        self.expect(")")?;
        Ok(names)
    }

    fn transition(&mut self, line: usize, keyed: bool, fence: Option<String>) -> Result<Transition, String> {
        let name = self.identifier()?;
        let params = self.params()?;
        self.expect("{")?;
        let mut transition = Transition {
            name,
            keyed,
            fence,
            params,
            requires: Vec::new(),
            ensures: Vec::new(),
            assignments: Vec::new(),
            line,
        };
        while !self.take("}") {
            let line = self.current().line;
            if self.at("require") {
                if !transition.assignments.is_empty() || !transition.ensures.is_empty() {
                    return Err(format!(
                        "line {line}: require predicates must precede ensure and set clauses"
                    ));
                }
                self.pos += 1;
                transition.requires.push(self.named_expr(line)?);
            } else if self.take("ensure") {
                if !transition.assignments.is_empty() {
                    return Err(format!("line {line}: ensure clauses must precede set assignments"));
                }
                self.after_rows.push("row".to_owned());
                transition.ensures.push(self.named_expr(line)?);
                self.after_rows.clear();
            } else if self.take("set") {
                let field = self.identifier()?;
                self.expect("=")?;
                let value = self.expression(0)?;
                self.expect(";")?;
                transition.assignments.push(Assignment { field, value, line });
            } else {
                return Err(self.error("require, ensure, set or '}'"));
            }
        }
        Ok(transition)
    }

    fn declared_query(&mut self, line: usize) -> Result<QueryDecl, String> {
        let name = self.identifier()?;
        self.expect("on")?;
        let table = self.identifier()?;
        self.expect("{")?;
        let mut query = QueryDecl {
            name,
            table,
            join: None,
            filters: Vec::new(),
            project: Vec::new(),
            order: Vec::new(),
            limit: 0,
            cardinality: QueryCardinality::Many,
            aggregate: None,
            line,
        };
        let mut cardinality = false;
        while !self.take("}") {
            if self.take("join") {
                if query.join.replace(self.identifier()?).is_some() {
                    return Err(self.error("one join"));
                }
                self.expect(";")?;
            } else if self.take("filter") {
                query.filters.push(self.query_column()?);
                self.expect(";")?;
            } else if self.take("project") {
                if !query.project.is_empty() {
                    return Err(self.error("one projection"));
                }
                query.project = self.query_columns()?;
                self.expect(";")?;
            } else if self.take("order") {
                if !query.order.is_empty() {
                    return Err(self.error("one ordering"));
                }
                query.order = self.query_columns()?;
                self.expect(";")?;
            } else if self.take("limit") {
                if query.limit != 0 {
                    return Err(self.error("one limit"));
                }
                let value = self.endpoint()?;
                query.limit = usize::try_from(value).map_err(|_| self.error("positive bounded query limit"))?;
                self.expect(";")?;
            } else if self.take("cardinality") {
                if cardinality {
                    return Err(self.error("one cardinality"));
                }
                cardinality = true;
                query.cardinality = if self.take("many") {
                    QueryCardinality::Many
                } else if self.take("optional") {
                    QueryCardinality::Optional
                } else if self.take("one") {
                    QueryCardinality::One
                } else {
                    return Err(self.error("many, optional or one"));
                };
                self.expect(";")?;
            } else if self.take("aggregate") {
                if query.aggregate.is_some() {
                    return Err(self.error("one aggregate"));
                }
                query.aggregate = Some(if self.take("count") {
                    QueryAggregate::Count
                } else if self.take("sum") {
                    QueryAggregate::Sum(self.query_column()?)
                } else {
                    return Err(self.error("count or sum FIELD"));
                });
                self.expect(";")?;
            } else {
                return Err(self.error("join, filter, project, order, limit, cardinality, aggregate or '}'"));
            }
        }
        if query.project.is_empty() || query.order.is_empty() || query.limit == 0 || !cardinality {
            return Err(format!(
                "line {line}: query requires project, order, limit and cardinality"
            ));
        }
        Ok(query)
    }

    fn query_columns(&mut self) -> Result<Vec<String>, String> {
        self.expect("(")?;
        let mut names = vec![self.query_column()?];
        while self.take(",") {
            names.push(self.query_column()?);
        }
        self.expect(")")?;
        Ok(names)
    }

    fn query_column(&mut self) -> Result<String, String> {
        let mut name = self.identifier()?;
        if self.take(".") {
            name.push('.');
            name.push_str(&self.identifier()?);
        }
        Ok(name)
    }

    fn multi_transition(&mut self, line: usize, keyed: bool) -> Result<MultiTransition, String> {
        let name = self.identifier()?;
        self.expect("(")?;
        let mut rows = Vec::new();
        loop {
            let line = self.current().line;
            let row = self.identifier()?;
            self.expect(":")?;
            rows.push(RowParticipant {
                name: row,
                table: self.identifier()?,
                line,
            });
            if self.take(")") {
                break;
            }
            self.expect(",")?;
        }
        if rows.len() < 2 {
            return Err(format!("line {line}: transaction requires at least two distinct rows"));
        }
        let params = self.params()?;
        self.expect("{")?;
        self.row_names = rows.iter().map(|row| row.name.clone()).collect();
        let mut transaction = MultiTransition {
            name,
            keyed,
            rows,
            params,
            requires: Vec::new(),
            preserves: Vec::new(),
            ensures: Vec::new(),
            assignments: Vec::new(),
            line,
        };
        while !self.take("}") {
            let line = self.current().line;
            if self.take("require") {
                if !transaction.assignments.is_empty() || !transaction.ensures.is_empty() {
                    return Err(format!(
                        "line {line}: require predicates must precede ensure and set clauses"
                    ));
                }
                transaction.requires.push(self.named_expr(line)?);
            } else if self.take("preserve") {
                if !transaction.assignments.is_empty() || !transaction.ensures.is_empty() {
                    return Err(format!(
                        "line {line}: preserve expressions must precede ensure and set clauses"
                    ));
                }
                transaction.preserves.push(self.named_expr(line)?);
            } else if self.take("ensure") {
                if !transaction.assignments.is_empty() {
                    return Err(format!("line {line}: ensure clauses must precede set assignments"));
                }
                self.after_rows = transaction.rows.iter().map(|row| row.name.clone()).collect();
                transaction.ensures.push(self.named_expr(line)?);
                self.after_rows.clear();
            } else if self.take("set") {
                let row = self.identifier()?;
                self.expect(".")?;
                let field = self.identifier()?;
                self.expect("=")?;
                let value = self.expression(0)?;
                self.expect(";")?;
                transaction.assignments.push(MultiAssignment {
                    row,
                    field,
                    value,
                    line,
                });
            } else {
                return Err(self.error("require, preserve, ensure, set or '}'"));
            }
        }
        self.row_names.clear();
        Ok(transaction)
    }

    fn binary_op(&self) -> Option<(BinaryOp, u8)> {
        let TokenKind::Symbol(symbol) = self.current().kind else {
            return None;
        };
        Some(match symbol {
            "||" => (BinaryOp::Or, 1),
            "&&" => (BinaryOp::And, 2),
            "==" => (BinaryOp::Eq, 3),
            "!=" => (BinaryOp::Ne, 3),
            "<" => (BinaryOp::Lt, 4),
            "<=" => (BinaryOp::Le, 4),
            ">" => (BinaryOp::Gt, 4),
            ">=" => (BinaryOp::Ge, 4),
            "+" => (BinaryOp::Add, 5),
            "-" => (BinaryOp::Sub, 5),
            "*" => (BinaryOp::Mul, 6),
            _ => return None,
        })
    }

    fn expression(&mut self, minimum: u8) -> Result<Expr, String> {
        let mut left = self.prefix()?;
        loop {
            if self.at(".") {
                self.pos += 1;
                let field = self.identifier()?;
                let line = left.line;
                left = Expr {
                    kind: ExprKind::Member {
                        value: Box::new(left),
                        field,
                    },
                    line,
                };
                continue;
            }
            let Some((op, precedence)) = self.binary_op() else {
                break;
            };
            if precedence < minimum {
                break;
            }
            let line = self.current().line;
            self.pos += 1;
            let right = self.expression(precedence + 1)?;
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                line,
            };
        }
        Ok(left)
    }

    fn prefix(&mut self) -> Result<Expr, String> {
        let line = self.current().line;
        let kind = if self.take("-") {
            if matches!(self.current().kind, TokenKind::Number(_)) {
                ExprKind::Int(self.integer(true, line)?)
            } else {
                ExprKind::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(self.prefix()?),
                }
            }
        } else if self.take("!") {
            ExprKind::Unary {
                op: UnaryOp::Not,
                expr: Box::new(self.prefix()?),
            }
        } else if self.take("(") {
            let expr = self.expression(0)?;
            self.expect(")")?;
            return Ok(expr);
        } else if self.at_typed("convert") || self.at_typed("narrow") {
            let narrowing = self.take("narrow");
            if !narrowing {
                self.expect("convert")?;
            }
            self.expect("[")?;
            let ty = self.type_name()?;
            self.expect("]")?;
            self.expect("(")?;
            let value = Box::new(self.expression(0)?);
            self.expect(")")?;
            ExprKind::Convert { ty, value, narrowing }
        } else if self.take_typed("decimal") {
            self.expect("[")?;
            let ty = self.identifier()?;
            self.expect("]")?;
            self.expect("(")?;
            let negative = self.take("-");
            let TokenKind::Number(digits) = self.current().kind else {
                return Err(self.error("decimal digits"));
            };
            let integral = digits
                .parse::<i128>()
                .map_err(|_| format!("line {line}: decimal literal exceeds scaled i64 range"))?;
            self.pos += 1;
            let fractional = if self.take(".") {
                let TokenKind::Number(digits) = self.current().kind else {
                    return Err(self.error("fractional decimal digits"));
                };
                self.pos += 1;
                digits.to_owned()
            } else {
                String::new()
            };
            self.expect(")")?;
            ExprKind::Decimal {
                ty,
                negative,
                integral,
                fractional,
            }
        } else if self.take_typed("big") {
            self.expect("[")?;
            let ty = self.identifier()?;
            self.expect("]")?;
            self.expect("(")?;
            let decimal = self.quoted()?.to_owned();
            self.expect(")")?;
            ExprKind::BigInt { ty, decimal }
        } else if self.take_typed("rescale") || self.take_typed("round") {
            let round = self.tokens[self.pos - 1].kind == TokenKind::Word("round");
            self.expect("[")?;
            let ty = self.identifier()?;
            self.expect("]")?;
            self.expect("(")?;
            let value = Box::new(self.expression(0)?);
            self.expect(")")?;
            if round {
                ExprKind::Round { ty, value }
            } else {
                ExprKind::Rescale { ty, value }
            }
        } else if self.take_typed("multiply") || self.take_typed("divide") {
            let divide = self.tokens[self.pos - 1].kind == TokenKind::Word("divide");
            self.expect("[")?;
            let ty = self.identifier()?;
            self.expect("]")?;
            self.expect("(")?;
            let left = Box::new(self.expression(0)?);
            self.expect(",")?;
            let right = Box::new(self.expression(0)?);
            self.expect(")")?;
            if divide {
                ExprKind::Divide { ty, left, right }
            } else {
                ExprKind::Multiply { ty, left, right }
            }
        } else if self.at_typed("text") || self.at_typed("bytes") {
            let text = self.take("text");
            if !text {
                self.expect("bytes")?;
            }
            self.expect("[")?;
            let ty = self.identifier()?;
            self.expect("]")?;
            self.expect("(")?;
            let kind = if text {
                ExprKind::Text {
                    ty,
                    value: self.text_literal()?,
                }
            } else {
                ExprKind::Bytes {
                    ty,
                    value: self.byte_literal()?,
                }
            };
            self.expect(")")?;
            kind
        } else if self.take_typed("length") {
            self.expect("[")?;
            let ty = self.identifier()?;
            self.expect("]")?;
            self.expect("(")?;
            let value = Box::new(self.expression(0)?);
            self.expect(")")?;
            ExprKind::Length { ty, value }
        } else if self.take_typed("items") {
            self.expect("[")?;
            let ty = self.type_name()?;
            self.expect("]")?;
            self.expect("(")?;
            let mut items = Vec::new();
            if !self.take(")") {
                loop {
                    if self.take("(") {
                        let key = self.expression(0)?;
                        self.expect(",")?;
                        let value = self.expression(0)?;
                        self.expect(")")?;
                        items.push((key, Some(value)));
                    } else {
                        items.push((self.expression(0)?, None));
                    }
                    if self.take(")") {
                        break;
                    }
                    self.expect(",")?;
                }
            }
            ExprKind::Collection { ty, items }
        } else if let Some(op) = self.collection_call() {
            self.pos += 1;
            let result = if self.take("[") {
                let ty = self.type_name()?;
                self.expect("]")?;
                Some(ty)
            } else {
                None
            };
            self.expect("(")?;
            let source = Box::new(self.expression(0)?);
            let mut args = Vec::new();
            let other = if op == CollectionOp::Join {
                self.expect(",")?;
                Some(Box::new(self.expression(0)?))
            } else {
                None
            };
            while self.take(",") {
                args.push(self.expression(0)?);
            }
            self.expect(")")?;
            ExprKind::CollectionOp {
                op,
                result,
                source,
                other,
                args,
            }
        } else if self.take("if") {
            let condition = Box::new(self.expression(0)?);
            let yes = Box::new(self.block_expr()?);
            self.expect("else")?;
            let no = Box::new(self.block_expr()?);
            ExprKind::If { condition, yes, no }
        } else if self.take("match") {
            let value = Box::new(self.expression(0)?);
            self.expect("{")?;
            let mut arms = Vec::new();
            if !self.take("}") {
                loop {
                    let line = self.current().line;
                    let ty = self.identifier()?;
                    self.expect(".")?;
                    let case = self.identifier()?;
                    let binding = if self.take("(") {
                        let name = self.identifier()?;
                        if name == "_" {
                            return Err(format!("line {line}: '_' cannot bind a match payload"));
                        }
                        self.expect(")")?;
                        Some(name)
                    } else {
                        None
                    };
                    self.expect("=>")?;
                    let value = self.expression(0)?;
                    arms.push(MatchArm {
                        ty,
                        case,
                        binding,
                        value,
                        line,
                    });
                    if self.take("}") {
                        break;
                    }
                    self.expect(",")?;
                    if self.take("}") {
                        break;
                    }
                }
            }
            ExprKind::Match { value, arms }
        } else if self.take("true") {
            ExprKind::Bool(true)
        } else if self.take("false") {
            ExprKind::Bool(false)
        } else if self.take("row") {
            self.expect(".")?;
            ExprKind::Var(format!("row.{}", self.identifier()?))
        } else if self.at("after")
            && matches!(
                self.tokens.get(self.pos + 1).map(|token| token.kind),
                Some(TokenKind::Symbol("."))
            )
            && matches!(self.tokens.get(self.pos + 2).map(|token| token.kind), Some(TokenKind::Word(row)) if self.after_rows.iter().any(|name| name == row))
        {
            let TokenKind::Word(row) = self.tokens[self.pos + 2].kind else {
                unreachable!()
            };
            self.pos += 3;
            self.expect(".")?;
            ExprKind::Var(format!("after.{row}.{}", self.identifier()?))
        } else if matches!(self.current().kind, TokenKind::Number(_)) {
            ExprKind::Int(self.integer(false, line)?)
        } else {
            let name = self.identifier()?;
            if self.at("{")
                && matches!(
                    (
                        self.tokens.get(self.pos + 1).map(|t| t.kind),
                        self.tokens.get(self.pos + 2).map(|t| t.kind)
                    ),
                    (Some(TokenKind::Word(_)), Some(TokenKind::Symbol(":")))
                )
            {
                self.expect("{")?;
                let mut fields = Vec::new();
                if !self.take("}") {
                    loop {
                        let field = self.identifier()?;
                        self.expect(":")?;
                        let value = self.expression(0)?;
                        fields.push((field, value));
                        if self.take("}") {
                            break;
                        }
                        self.expect(",")?;
                        if self.take("}") {
                            break;
                        }
                    }
                }
                ExprKind::Record { ty: name, fields }
            } else if self.take(".") {
                let member = self.identifier()?;
                if self.row_names.iter().any(|row| row == &name) {
                    ExprKind::Var(format!("{name}.{member}"))
                } else if self.take("(") {
                    let value = self.expression(0)?;
                    self.expect(")")?;
                    ExprKind::Variant {
                        ty: name,
                        case: member,
                        payload: Some(Box::new(value)),
                    }
                } else {
                    ExprKind::Member {
                        value: Box::new(Expr {
                            kind: ExprKind::Var(name),
                            line,
                        }),
                        field: member,
                    }
                }
            } else if self.take("(") {
                let mut args = Vec::new();
                if !self.take(")") {
                    loop {
                        args.push(self.expression(0)?);
                        if self.take(")") {
                            break;
                        }
                        self.expect(",")?;
                        if self.take(")") {
                            break;
                        }
                    }
                }
                ExprKind::Call { name, args }
            } else {
                ExprKind::Var(name)
            }
        };
        Ok(Expr { kind, line })
    }
}

pub fn parse(source: &str) -> Result<Program, String> {
    let tokens = lex(source)?;
    // Untyped calls resolve to declared functions, including forward calls.
    // Explicit op[Type](...) remains an intrinsic even when its name is shadowed.
    let mut shadowed_collections = Vec::new();
    for pair in tokens.windows(2) {
        if let (TokenKind::Word("fn"), TokenKind::Word(name)) = (pair[0].kind, pair[1].kind) {
            if let Some(op) = collection_op(name) {
                if !shadowed_collections.contains(&op) {
                    shadowed_collections.push(op);
                }
            }
        }
    }
    Parser {
        tokens,
        pos: 0,
        row_names: Vec::new(),
        after_rows: Vec::new(),
        shadowed_collections,
    }
    .program()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn body(expression: &str) -> Expr {
        parse(&format!("fn f() -> Bool {{ {expression} }}"))
            .unwrap()
            .functions
            .remove(0)
            .body
    }

    fn binary(expr: &Expr, expected: BinaryOp) -> (&Expr, &Expr) {
        let ExprKind::Binary { op, left, right } = &expr.kind else {
            panic!("expected binary expression: {expr:?}");
        };
        assert_eq!(*op, expected);
        (left, right)
    }

    #[test]
    fn ensured_operations_parse_old_and_new_rows_only_in_their_clauses() {
        let source = include_str!("../examples/ensured-transfer.ral");
        let program = parse(source).unwrap();
        let transition = &program.tables[0].transitions[0];
        assert_eq!(transition.requires.len(), 1);
        assert_eq!(transition.ensures.len(), 2);
        let ExprKind::Binary { left, right, .. } = &transition.ensures[0].expr.kind else {
            panic!("expected comparison");
        };
        assert!(matches!(&left.kind, ExprKind::Var(name) if name == "after.row.balance"));
        let ExprKind::Binary { left, .. } = &right.kind else {
            panic!("expected old balance plus amount");
        };
        assert!(matches!(&left.kind, ExprKind::Var(name) if name == "row.balance"));
        let transaction = &program.transactions[0];
        assert_eq!(transaction.ensures.len(), 4);
        let ExprKind::Binary { left, .. } = &transaction.ensures[0].expr.kind else {
            panic!("expected comparison");
        };
        let ExprKind::Binary { left, right, .. } = &left.kind else {
            panic!("expected combined balances");
        };
        assert!(matches!(&left.kind, ExprKind::Var(name) if name == "after.source.balance"));
        assert!(matches!(&right.kind, ExprKind::Var(name) if name == "after.destination.balance"));

        for invalid in [
            "require late: true; set balance = row.balance; ensure post: true;",
            "ensure post: true; require late: true; set balance = row.balance;",
        ] {
            let source = format!("type N = Int[0, 5]; table T {{ balance: N; transition t() {{ {invalid} }} }}");
            assert!(parse(&source).is_err());
        }
        let source = "type N = Int[0, 5]; table T { balance: N; transition t() {
            ensure post: true; set balance = row.balance; preserve late: balance;
        } }";
        assert!(parse(source).is_err());
        // `after` remains an ordinary identifier outside operation postconditions.
        assert!(parse("type N = Int[0, 5]; fn after(after: N) -> N { ensure same: result == after; after }").is_ok());
    }

    #[test]
    fn keyed_and_ordinary_transitions_can_share_a_table() {
        let program = parse(
            r#"
            type Amount = Int[0, 100];
            table Counter {
                value: Amount;
                keyed transition apply(delta: Amount) {
                    require fits: row.value + delta <= 100;
                    set value = row.value + delta;
                }
                transition clear() { set value = 0; }
            }
        "#,
        )
        .unwrap();
        let transitions = &program.tables[0].transitions;
        assert_eq!(transitions.len(), 2);
        assert!(transitions[0].keyed);
        assert!(!transitions[1].keyed);
        assert_eq!(transitions[0].params[0].name, "delta");
        assert_eq!(transitions[0].requires.len(), 1);
        binary(&transitions[0].requires[0].expr, BinaryOp::Le);
        binary(&transitions[0].assignments[0].value, BinaryOp::Add);
        assert!(matches!(transitions[1].assignments[0].value.kind, ExprKind::Int(0)));
    }

    #[test]
    fn ownership_declaration_is_optional_and_can_follow_other_table_items() {
        let program = parse(
            r#"
            type Owner = Int[0, 10];
            table Unowned { value: Bool; }
            table Inventory {
                value: Bool;
                transition toggle() { set value = !row.value; }
                owned by owner_id;
                owner_id: Owner;
                invariant valid_owner: row.owner_id >= 0;
            }
        "#,
        )
        .unwrap();
        assert_eq!(program.tables[0].owner, None);
        assert_eq!(program.tables[1].owner.as_deref(), Some("owner_id"));
        assert_eq!(
            program.tables[1]
                .fields
                .iter()
                .map(|field| field.name.as_str())
                .collect::<Vec<_>>(),
            ["value", "owner_id"]
        );
        assert_eq!(program.tables[1].transitions[0].assignments[0].field, "value");
    }

    #[test]
    fn malformed_or_duplicate_ownership_declarations_are_rejected() {
        for source in [
            "table T { owned owner_id; }",
            "table T { owned by; }",
            "table T { owned by 1; }",
            "table T { owned by owner_id }",
            "table T { owned by owner_id; owned by other; }",
            "table T { owned by owner_id; owned by owner_id; }",
            "table T { owned by owner_id; owned: Bool; }",
            "table T { owned by owner_id; by: Bool; }",
            "fn owned() -> Bool { true }",
            "fn by() -> Bool { true }",
        ] {
            let error = parse(source).expect_err(source);
            assert!(error.starts_with("line "), "{source}: {error}");
        }
        let error = parse("table T {\n owned by owner_id;\n owned by owner_id;\n}").unwrap_err();
        assert!(error.contains("line 3: duplicate ownership declaration"), "{error}");
    }

    #[test]
    fn malformed_keyed_modifiers_and_keyword_identifiers_are_rejected() {
        for source in [
            "table T { keyed apply() {} }",
            "table T { keyed keyed transition apply() {} }",
            "table T { transition keyed apply() {} }",
            "table T { keyed invariant valid: true; }",
            "table T { keyed value: Bool; }",
            "keyed table T { value: Bool; }",
            "table keyed { value: Bool; }",
            "fn keyed() -> Bool { true }",
            "table T { keyed: Bool; }",
            "table T { transition keyed() {} }",
            "table T { keyed transition apply(keyed: Bool) {} }",
            "table T { value: Bool; keyed transition apply() { set value = true; require late: true; } }",
        ] {
            assert!(parse(source).is_err(), "invalid source admitted: {source}");
        }
    }

    #[test]
    fn precedence_and_left_associativity() {
        let expr = body("!false || 1 + 2 * 3 < 8 == true && 9 - 4 - 2 >= 0");
        let (not, and) = binary(&expr, BinaryOp::Or);
        assert!(matches!(not.kind, ExprKind::Unary { op: UnaryOp::Not, .. }));
        let (eq, ge) = binary(and, BinaryOp::And);
        let (lt, _) = binary(eq, BinaryOp::Eq);
        let (add, _) = binary(lt, BinaryOp::Lt);
        let (_, mul) = binary(add, BinaryOp::Add);
        binary(mul, BinaryOp::Mul);
        let (sub, _) = binary(ge, BinaryOp::Ge);
        let (left_sub, _) = binary(sub, BinaryOp::Sub);
        binary(left_sub, BinaryOp::Sub);
        let expr = body("-(1 + 2) * 3");
        let (neg, _) = binary(&expr, BinaryOp::Mul);
        assert!(matches!(neg.kind, ExprKind::Unary { op: UnaryOp::Neg, .. }));
    }

    #[test]
    fn signed_i64_boundaries() {
        let program =
            parse("type N = Int[-9223372036854775808, 9223372036854775807];\nfn min() -> N { -9223372036854775808 }")
                .unwrap();
        assert!(matches!(
            program.types[0].shape,
            TypeShape::Range {
                min: i64::MIN,
                max: i64::MAX
            }
        ));
        assert!(matches!(program.functions[0].body.kind, ExprKind::Int(i64::MIN)));
        for value in ["9223372036854775808", "-9223372036854775809", "18446744073709551616"] {
            let error = parse(&format!("// header\nfn f() -> N {{ {value} }}")).unwrap_err();
            assert!(error.contains("line 2") && error.contains("i64"), "{error}");
            assert!(parse(&format!("type N = Int[{value}, 0];")).is_err());
        }
    }

    #[test]
    fn complete_profile_and_nested_expressions() {
        let program = parse(
            r#"
            // declarations are independent of nominal checking
            type Quantity = Int[0, 1000000];
            enum Status { Open, Closed }
            fn remaining(x: Quantity, y: Quantity) -> Quantity {
                if x >= y { x - y } else { 0 }
            }
            fn choose(s: Status, b: Bool) -> Quantity {
                match s {
                    Status.Open => if b { remaining(3, remaining(2, 1)) } else { 0 },
                    Status.Closed => match s { Status.Open => 1, Status.Closed => 0 },
                }
            }
            table Inventory {
                stock: Quantity;
                reserved: Quantity;
                total: Quantity;
                status: Status;
                invariant conservation: row.stock + row.reserved == row.total;
                transition reserve(q: Quantity) {
                    require positive: q > 0;
                    require open: row.status == Status.Open;
                    require enough: row.stock >= q;
                    set stock = row.stock - q;
                    set reserved = row.reserved + q;
                }
            }
        "#,
        )
        .unwrap();
        assert_eq!(program.types.len(), 2);
        assert_eq!(program.functions.len(), 2);
        let table = &program.tables[0];
        assert_eq!(table.fields.len(), 4);
        let transition = &table.transitions[0];
        assert_eq!(
            transition.requires.iter().map(|r| r.name.as_str()).collect::<Vec<_>>(),
            ["positive", "open", "enough"]
        );
        assert_eq!(transition.assignments.len(), 2);
        let (row, _) = binary(&transition.assignments[0].value, BinaryOp::Sub);
        assert!(matches!(&row.kind, ExprKind::Var(name) if name == "row.stock"));
        let ExprKind::Match { arms, .. } = &program.functions[1].body.kind else {
            panic!();
        };
        assert_eq!(arms.len(), 2);
        assert_eq!(arms[0].ty, "Status");
        assert_eq!(arms[0].case, "Open");
        let ExprKind::If { yes, .. } = &arms[0].value.kind else {
            panic!();
        };
        let ExprKind::Call { name, args } = &yes.kind else {
            panic!();
        };
        assert_eq!(name, "remaining");
        assert!(matches!(args[1].kind, ExprKind::Call { .. }));
    }

    #[test]
    fn malformed_and_unsupported_source_is_not_skipped() {
        for source in [
            "fn f() -> Bool { true } trailing",
            "type N = Int[0, 1]; ;",
            "type N = Int[0, 1]",
            "fn f() -> Bool { true; }",
            "fn f() -> Bool { true false }",
            "fn f() -> N { 12abc }",
            "fn f() -> N { 1 / 2 }",
            "fn f() -> N { 1.0 }",
            "fn f() -> N { [1, 2] }",
            "fn f() -> N { if true { 1 } }",
            "fn f() -> N { match s { _ => 1 } }",
            "fn f() -> N { match s { S.A => 1 S.B => 2 } }",
            "fn f() -> N { call(1,,2) }",
            "fn f() -> N { row }",
            "fn f() -> Bool { true & false }",
            "fn f() -> Bool { true | false }",
            "fn f() -> N { +1 }",
            "table T { x: N; transition change() { set x = 1; require late: true; } }",
            "table T { x: N;",
            "/* not a supported comment */",
            "enum S { A B }",
            "type N = Int[0, 1]; @",
            "fn café() -> Bool { true }",
        ] {
            let error = parse(source).expect_err(source);
            assert!(error.starts_with("line "), "{source}: {error}");
        }
    }

    #[test]
    fn reserved_names_and_line_diagnostics() {
        for keyword in [
            "type",
            "enum",
            "fn",
            "table",
            "invariant",
            "transition",
            "owned",
            "by",
            "require",
            "set",
            "if",
            "else",
            "match",
            "true",
            "false",
            "row",
            "Int",
            "Bool",
            "Option",
            "Result",
        ] {
            for source in [
                format!("type {keyword} = Int[0, 1];"),
                format!("enum E {{ {keyword} }}"),
                format!("fn f({keyword}: Bool) -> Bool {{ true }}"),
                format!("table T {{ {keyword}: Bool; }}"),
            ] {
                assert!(parse(&source).is_err(), "{source}");
            }
        }
        let error = parse("// ignored @ 😀\r\ntype N = Int[0, 1];\r\nfn f() -> N {\n @\n}").unwrap_err();
        assert!(error.starts_with("line 4:"), "{error}");
        let error = parse("fn f() -> Bool {\n true\n").unwrap_err();
        assert!(error.starts_with("line 3:"), "{error}");
    }

    #[test]
    fn sum_declarations_constructors_and_scoped_match_patterns_parse() {
        let program = parse(
            r#"
            type Maybe = Option[Units];
            type Checked = Result[Bool, Failure];
            type Units = Int[0, 5];
            enum Failure { Missing, Denied }
            fn choose(value: Maybe, flag: Bool) -> Checked {
                match value {
                    Maybe.None => Checked.Err(Failure.Missing),
                    Maybe.Some(flag) => if flag > 0 {
                        Checked.Ok(true)
                    } else {
                        match value {
                            Maybe.None => Checked.Ok(false),
                            Maybe.Some(other) => Checked.Err(Failure.Denied),
                        }
                    },
                }
            }
        "#,
        )
        .unwrap();
        assert!(matches!(&program.types[0].shape, TypeShape::Option(ty) if ty == "Units"));
        assert!(matches!(&program.types[1].shape, TypeShape::Result { ok, err } if ok == "Bool" && err == "Failure"));
        let ExprKind::Match { arms, .. } = &program.functions[0].body.kind else {
            panic!("expected match")
        };
        assert_eq!(arms[0].binding, None);
        assert_eq!(arms[1].binding.as_deref(), Some("flag"));
        let ExprKind::If { no, .. } = &arms[1].value.kind else {
            panic!("expected if")
        };
        let ExprKind::Match { arms: nested, .. } = &no.kind else {
            panic!("expected nested match")
        };
        assert_eq!(nested[1].binding.as_deref(), Some("other"));
    }

    #[test]
    fn sum_syntax_rejects_malformed_arity_and_pattern_binders() {
        for source in [
            "type Maybe = Option[];",
            "type Maybe = Option[Bool, Bool];",
            "type Checked = Result[Bool];",
            "type Checked = Result[Bool, Bool, Bool];",
            "fn f() -> Bool { M.Some(1, 2) }",
            "fn f() -> Bool { M.Some() }",
            "fn f() -> Bool { match m { M.Some(x, y) => true } }",
            "fn f() -> Bool { match m { M.Some() => true } }",
            "fn f() -> Bool { match m { M.Some(row) => true } }",
            "fn f() -> Bool { match m { M.Some(_) => true } }",
            "fn f() -> Bool { match m { M.Some(Option) => true } }",
        ] {
            let error = parse(source).expect_err(source);
            assert!(error.starts_with("line "), "{source}: {error}");
        }
    }

    #[test]
    fn semantic_rejections_remain_verifier_responsibility() {
        let expr = body("match unknown { S.A => 1, S.A => 2 }");
        let ExprKind::Match { arms, .. } = expr.kind else {
            panic!();
        };
        assert_eq!(arms.len(), 2);
        assert_eq!(arms[0].case, arms[1].case);
        assert!(
            parse("type N = Int[10, 0]; type N = Int[0, 1]; fn f(x: Unknown, x: Bool) -> Missing { x * x }").is_ok()
        );
    }
    #[test]
    fn combined_application_declarations_retain_every_resource() {
        let program = parse(
            r#"
            type N = Int[0, 100];
            type Coin = Decimal[2, 0, 1000];
            record Choice { amount: N; }
            variant Outcome { Good(Choice), Bad }
            fn id(x: N) -> N { ensure same: result == x; x }
            coordinator Lease { permit role 0; }
            table Account {
                version 1; owned by owner_id; tenant by tenant_id; permit read role 2 when tenant_id = 1;
                audit; observe;
                owner_id: N; tenant_id: N; value: N;
                unique (owner_id); index (value);
                fenced Lease transition change(delta: N) { set value = row.value + delta; }
            }
            table Work { x: N; held: Bool; transition apply(msg: N) { set x = msg; } }
            transaction transfer(a: Account, b: Account)(delta: N) {
                require available: a.value >= delta;
                preserve unchanged: a.owner_id + b.owner_id;
                set a.value = a.value - delta;
                set b.value = b.value + delta;
            }
            queue Mail { message: N; version 1; attempts 3; effect Work.apply; }
            job Timer { checkpoint: N; attempts 3; period_ms 100; effect Work.apply; }
            object_store Vault(1024, 2048) { permit read role 2; permit write role 2; }
            route Summary { method: GET; table: Account; version: 1; format: json; stream; }
            client Remote { host: private.test; port: 443; timeout: 200; tls: true;
                path: /count; method: POST; request { amount: N; }
                response { count: N; } permit role 2; }
            evolve Work { previous { x: N; held: Bool; } map x from x; map held from held; }
            retention Work { expires x; hold held; }
            collection Ordered: Seq[N, 4] = sort(asc);
            stream Upload[32] { borrow transfer as view; release view; move transfer to worker; finish worker; }
        "#,
        )
        .unwrap();
        assert_eq!(program.tables.len(), 2);
        assert!(program.tables[0].audit && program.tables[0].observe);
        assert_eq!(program.tables[0].foreign_keys.len(), 0);
        assert_eq!(program.tables[0].uniques.len(), 1);
        assert_eq!(program.tables[0].policies.len(), 1);
        assert_eq!(program.transactions[0].rows.len(), 2);
        assert_eq!(program.routes[0].version, 1);
        assert_eq!(program.queues[0].effect, "apply");
        assert_eq!(program.jobs[0].period_ms, Some(100));
        assert_eq!(program.clients[0].allowed_roles, vec![2]);
        assert_eq!(program.stores[0].quota_bytes, 2048);
        assert_eq!(program.stores[0].read_roles, vec![2]);
        assert_eq!(program.stores[0].write_roles, vec![2]);
        assert_eq!(program.evolutions[0].mappings.len(), 2);
        assert_eq!(program.retentions.len(), 1);
        assert_eq!(program.collections[0].op, CollectionOp::SortAsc);
        assert_eq!(program.streams[0].steps.len(), 4);
        assert!(matches!(program.types[2].shape, TypeShape::Record { .. }));
        assert!(matches!(program.types[3].shape, TypeShape::Variant(_)));
    }

    #[test]
    fn parses_bounded_collection_and_stream_declarations() {
        let program = parse("type N = Int[-5, 5]; collection A: Seq[N, 4] = add(-2); collection B: Map[N, N, 3] = join; stream Bulk[4096];").unwrap();
        assert_eq!(program.streams[0].capacity, 4096);
        assert_eq!(program.streams[0].steps[0].kind, StreamStepKind::Move);
        assert_eq!(program.streams[0].steps[1].kind, StreamStepKind::Finish);
        let explicit = parse(
            "stream Upload[32] { borrow transfer as view; release view; move transfer to worker; finish worker; }",
        )
        .unwrap();
        assert_eq!(explicit.streams[0].steps.len(), 4);
        assert_eq!(program.collections[0].capacity, 4);
        assert_eq!(program.collections[0].args, vec![-2]);
        assert_eq!(program.collections[0].op, CollectionOp::Add);
        assert_eq!(program.collections[1].kind, CollectionKind::Map);
        assert_eq!(program.collections[1].op, CollectionOp::Join);
        for malformed in [
            "stream X[0];",
            "stream X[65537];",
            "collection X: Seq[N, 0] = add(1);",
            "collection X: Map[N, N, 1] = sort(lateral);",
        ] {
            assert!(parse(malformed).is_err(), "{malformed}");
        }
    }

    #[test]
    fn relational_declarations_preserve_key_order_and_reject_malformed_versions() {
        let parsed = parse("type N = Int[0,100]; table Parent { version 3; code: N; unique (code); index (code, id); } table Child { version 3; parent: N; foreign (parent) references Parent (id); }").unwrap();
        assert_eq!(parsed.tables[0].version, Some(3));
        assert_eq!(parsed.tables[0].uniques, vec![vec!["code"]]);
        assert_eq!(parsed.tables[0].indexes, vec![vec!["code", "id"]]);
        assert_eq!(parsed.tables[1].foreign_keys[0].target_fields, ["id"]);
        for source in [
            "table T { version -1; }",
            "table T { version 2147483648; }",
            "table T { version 1; version 2; }",
            "table T { unique (); }",
        ] {
            assert!(parse(source).is_err(), "{source}");
        }
    }

    #[test]
    fn tenant_and_role_policies_are_explicit_and_unambiguous() {
        let program = parse(
            r#"
            type Tenant = Int[0, 12];
            table T {
                tenant by tenant_id;
                permit read role 2 when tenant_id = 5;
                permit write role 2;
                tenant_id: Tenant;
            }
        "#,
        )
        .unwrap();
        let table = &program.tables[0];
        assert_eq!(table.tenant.as_deref(), Some("tenant_id"));
        assert_eq!(table.policies[0].action, "read");
        assert_eq!(table.policies[0].role, 2);
        assert_eq!(table.policies[0].attribute, Some(("tenant_id".into(), 5)));
        for source in [
            "table T { tenant by tenant_id; tenant by tenant_id; }",
            "table T { tenant tenant_id; }",
            "table T { permit read role; }",
            "table T { permit execute role 2; }",
            "table T { permit write role 2 when field == 5; }",
        ] {
            assert!(parse(source).is_err(), "invalid tenant policy admitted");
        }
    }

    #[test]
    fn closed_http_client_declaration_parses_with_bounded_typed_fields() {
        let parsed = parse("type N = Int[0, 10]; client Remote { host: unresolvable.invalid; port: 443; timeout: 50; tls: true; path: /v1/count; method: POST; request { count: N; } response { count: N; } permit role 3; }").unwrap();
        assert_eq!(parsed.clients.len(), 1);
        assert_eq!(parsed.clients[0].host, "unresolvable.invalid");
        assert_eq!(parsed.clients[0].path, "/v1/count");
        assert_eq!(parsed.clients[0].request[0].ty, "N");
        assert_eq!(parsed.clients[0].timeout_ms, 50);
        assert_eq!(parsed.clients[0].allowed_roles, vec![3]);
    }

    #[test]
    fn table_audit_and_events_are_explicit_and_unique() {
        let program = parse("table Orders { audit; observe; active: Bool; } table Other { active: Bool; }").unwrap();
        assert!(program.tables[0].audit && program.tables[0].observe);
        assert!(!program.tables[1].audit && !program.tables[1].observe);
        for source in ["table Orders { audit; audit; }", "table Orders { observe; observe; }"] {
            assert!(parse(source).is_err(), "{source}");
        }
    }
}
