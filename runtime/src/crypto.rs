//! Checked source crypto entry points. Generated native Rust invokes these
//! operations directly; there is no AST evaluator or secret-to-wire conversion.
use super::scope::RequestScope;
use super::{
    auth, evolution, open_database, secrets, security, transaction, typed_value, Application, Failure, Field,
    Principal, Schema, TypedValue, BODY_LIMIT,
};
use rusqlite::Connection;
use serde_json::{json, Value};
use std::{
    io::{Read, Write},
    path::Path,
};

pub struct CryptoSpec {
    pub name: &'static str,
    pub roles: &'static [i64],
    pub input_fields: &'static [Field],
    pub input_max: &'static [usize],
    pub output_max: usize,
    pub apply: for<'a> fn(&Context<'a>, &[&[u8]]) -> Result<Output, Error>,
}

pub enum Output {
    Bytes(Vec<u8>),
    Bool(bool),
}

// Secret is intentionally opaque: no Debug/Display/Serialize/AsRef/Deref,
// no conversion to Output, and no caller-visible raw bytes accessor.
pub struct SecretRef<'a> {
    value: SecretValue<'a>,
}
enum SecretValue<'a> {
    Borrowed(&'a secrets::Secret),
    Owned(secrets::Secret),
}
impl SecretRef<'_> {
    fn inner(&self) -> &secrets::Secret {
        match &self.value {
            SecretValue::Borrowed(value) => value,
            SecretValue::Owned(value) => value,
        }
    }
}

pub struct Context<'a> {
    store: &'a secrets::SecretStore,
}
#[derive(Clone, Copy)]
pub enum Error {
    KeyMissing,
    InvalidKey,
    InvalidCiphertext,
    AuthenticationFailed,
    RngUnavailable,
    OperationFailed,
}
impl Error {
    fn failure(self) -> Failure {
        let (status, code, message) = match self {
            Self::KeyMissing => (503, "crypto_key_missing", "operator secret not provisioned"),
            Self::InvalidKey => (503, "crypto_invalid_key", "operator key does not match operation"),
            Self::InvalidCiphertext => (400, "crypto_invalid_ciphertext", "invalid authenticated ciphertext"),
            Self::AuthenticationFailed => (400, "crypto_authentication_failed", "ciphertext authentication failed"),
            Self::RngUnavailable => (503, "crypto_rng_unavailable", "system randomness unavailable"),
            Self::OperationFailed => (503, "crypto_failed", "crypto backend operation failed"),
        };
        Failure::new(status, code, message)
    }
}
fn backend(message: &'static str) -> Error {
    match message {
        "invalid encryption key" | "invalid signing key" => Error::InvalidKey,
        "invalid ciphertext" => Error::InvalidCiphertext,
        "authentication failed" => Error::AuthenticationFailed,
        "secure randomness unavailable" => Error::RngUnavailable,
        _ => Error::OperationFailed,
    }
}
impl<'a> Context<'a> {
    pub fn secret(&self, name: &'static str, max: usize) -> Result<SecretRef<'a>, Error> {
        let value = self.store.lookup(name).ok_or(Error::KeyMissing)?;
        if value.bytes().len() > max {
            return Err(Error::InvalidKey);
        }
        Ok(SecretRef {
            value: SecretValue::Borrowed(value),
        })
    }
    pub fn random(&self, size: usize) -> Result<SecretRef<'a>, Error> {
        if !(1..=4096).contains(&size) {
            return Err(Error::OperationFailed);
        }
        Ok(SecretRef {
            value: SecretValue::Owned(secrets::random_secret(size).map_err(backend)?),
        })
    }
    pub fn hash(&self, bytes: &[u8]) -> Vec<u8> {
        secrets::sha256(bytes).to_vec()
    }
    pub fn hash_secret(&self, secret: &SecretRef<'_>) -> Vec<u8> {
        self.hash(secret.inner().bytes())
    }
    pub fn mac(&self, key: &SecretRef<'_>, message: &[u8]) -> Vec<u8> {
        secrets::mac(key.inner(), message).to_vec()
    }
    pub fn verify_mac(&self, key: &SecretRef<'_>, message: &[u8], tag: &[u8]) -> bool {
        secrets::verify_mac(key.inner(), message, tag)
    }
    pub fn sign(&self, key: &SecretRef<'_>, message: &[u8]) -> Result<Vec<u8>, Error> {
        secrets::sign(key.inner(), message)
            .map(|(_, sig)| sig.to_vec())
            .map_err(backend)
    }
    pub fn verify_signature(&self, public: &[u8], message: &[u8], signature: &[u8]) -> bool {
        secrets::verify_signature(public, message, signature)
    }
    pub fn seal(&self, key: &SecretRef<'_>, plaintext: &[u8], aad: &[u8]) -> Result<Vec<u8>, Error> {
        secrets::seal(key.inner(), plaintext, aad).map_err(backend)
    }
    pub fn seal_secret(&self, key: &SecretRef<'_>, plaintext: &SecretRef<'_>, aad: &[u8]) -> Result<Vec<u8>, Error> {
        secrets::seal(key.inner(), plaintext.inner().bytes(), aad).map_err(backend)
    }
    pub fn open(&self, key: &SecretRef<'_>, ciphertext: &[u8], aad: &[u8]) -> Result<SecretRef<'a>, Error> {
        Ok(SecretRef {
            value: SecretValue::Owned(secrets::open(key.inner(), ciphertext, aad).map_err(backend)?),
        })
    }
    pub fn password_hash(&self, password: &SecretRef<'_>) -> Result<Vec<u8>, Error> {
        Ok(secrets::password_hash(password.inner())
            .map_err(backend)?
            .to_bytes()
            .to_vec())
    }
    pub fn password_verify(&self, password: &SecretRef<'_>, hash: &[u8]) -> bool {
        secrets::PasswordHash::from_bytes(hash)
            .is_some_and(|stored| secrets::password_verify(password.inner(), &stored))
    }
    pub fn secret_equal(&self, left: &SecretRef<'_>, right: &SecretRef<'_>) -> bool {
        secrets::secret_equal(left.inner(), right.inner())
    }
}

/// A JSON object of precisely the declared public Bytes fields, using the
/// same canonical base64 representation as other typed JSON requests.
pub(super) fn http_limit(entry: &CryptoSpec) -> usize {
    entry
        .input_fields
        .iter()
        .zip(entry.input_max)
        .fold(2usize, |sum, (field, max)| {
            sum.saturating_add(field.name.len())
                .saturating_add(6)
                .saturating_add((max.saturating_add(2) / 3).saturating_mul(4))
        })
        .min(BODY_LIMIT)
}

pub(super) fn http_input(entry: &CryptoSpec, body: &[u8]) -> Result<Vec<Vec<u8>>, Failure> {
    let values = typed_value::decode_json(body, entry.input_fields)
        .map_err(|_| Failure::new(400, "crypto_invalid_input", "invalid declared crypto input"))?;
    values
        .into_iter()
        .map(|value| match value {
            TypedValue::Bytes(bytes) => Ok(bytes),
            _ => Err(Failure::internal("invalid crypto input descriptor")),
        })
        .collect()
}

fn execute(
    entry: &CryptoSpec,
    schema: &Schema,
    connection: &mut Option<Connection>,
    principal: Principal,
    generation: Option<&str>,
    store: Option<&secrets::SecretStore>,
    inputs: &[&[u8]],
    scope: Option<&RequestScope>,
) -> Result<Output, Failure> {
    if inputs.len() != entry.input_max.len()
        || inputs
            .iter()
            .zip(entry.input_max)
            .any(|(bytes, max)| bytes.len() > *max)
    {
        return Err(Failure::new(
            413,
            "crypto_input_too_large",
            "crypto input exceeds declared bounds",
        ));
    }
    // transaction() checks the schema (including history metadata) before
    // invoking its closure. Reject unauthorized callers first, then recheck
    // live authority inside every transaction attempt before using any key.
    let resource = format!("crypto/{}", entry.name);
    security::authorize_named_resource(
        connection
            .as_ref()
            .ok_or_else(|| Failure::internal("missing worker connection"))?,
        principal,
        &resource,
        "write",
        entry.roles,
    )?;
    transaction(connection, schema, true, |db| {
        if let Some(scope) = scope {
            scope.check().map_err(scope_error)?;
        }
        security::authorize_named_resource(db, principal, &resource, "write", entry.roles)?;
        evolution::require_generation(db, generation)?;
        if let Some(scope) = scope {
            scope.check().map_err(scope_error)?;
        }
        let store = store.ok_or_else(|| Failure::new(503, "crypto_key_missing", "operator secret not provisioned"))?;
        let output = (entry.apply)(&Context { store }, inputs).map_err(Error::failure)?;
        let valid = match &output {
            Output::Bytes(bytes) => entry.output_max != 0 && bytes.len() <= entry.output_max,
            Output::Bool(_) => entry.output_max == 0,
        };
        if !valid {
            return Err(Failure::internal("crypto output violated verified source type"));
        }
        if let Some(scope) = scope {
            scope.check().map_err(scope_error)?;
        }
        Ok(output)
    })
}

fn scope_error(error: super::scope::ScopeError) -> Failure {
    match error {
        super::scope::ScopeError::Cancelled => Failure::new(499, "request_cancelled", "request cancelled"),
        super::scope::ScopeError::DeadlineExceeded => {
            Failure::new(504, "deadline_exceeded", "request deadline exceeded")
        }
    }
}

pub(super) fn http(
    entry: &CryptoSpec,
    schema: &Schema,
    connection: &mut Option<Connection>,
    principal: Principal,
    generation: Option<&str>,
    store: Option<&secrets::SecretStore>,
    body: &[u8],
    scope: &RequestScope,
) -> Result<(u16, Value), Failure> {
    let inputs = http_input(entry, body)?;
    let borrowed: Vec<&[u8]> = inputs.iter().map(Vec::as_slice).collect();
    let output = execute(
        entry,
        schema,
        connection,
        principal,
        generation,
        store,
        &borrowed,
        Some(scope),
    )?;
    scope.check().map_err(scope_error)?;
    let value = match output {
        Output::Bytes(bytes) => {
            use base64::Engine;
            json!({"result": base64::engine::general_purpose::STANDARD.encode(bytes)})
        }
        Output::Bool(value) => json!({"result": value}),
    };
    Ok((200, value))
}

fn read_inputs(limits: &[usize]) -> Result<(Vec<u8>, Vec<(usize, usize)>), Failure> {
    let total: usize = limits.iter().sum::<usize>() + 4 * limits.len();
    let mut framed = Vec::new();
    std::io::stdin()
        .take((total + 1) as u64)
        .read_to_end(&mut framed)
        .map_err(|_| Failure::new(400, "crypto_invalid_input", "cannot read bounded crypto input"))?;
    if framed.len() > total {
        return Err(Failure::new(
            413,
            "crypto_input_too_large",
            "crypto input exceeds declared bounds",
        ));
    }
    let mut at = 0;
    let mut ranges = Vec::with_capacity(limits.len());
    for &limit in limits {
        let length: [u8; 4] = framed
            .get(at..at + 4)
            .and_then(|bytes| bytes.try_into().ok())
            .ok_or_else(|| Failure::new(400, "crypto_invalid_input", "incomplete length-prefixed crypto input"))?;
        at += 4;
        let size = u32::from_le_bytes(length) as usize;
        if size > limit {
            return Err(Failure::new(
                413,
                "crypto_input_too_large",
                "crypto input exceeds declared bounds",
            ));
        }
        if framed.get(at..at + size).is_none() {
            return Err(Failure::new(400, "crypto_invalid_input", "incomplete crypto input"));
        }
        ranges.push((at, at + size));
        at += size;
    }
    if at != framed.len() {
        return Err(Failure::new(
            400,
            "crypto_invalid_input",
            "unexpected trailing crypto input",
        ));
    }
    Ok((framed, ranges))
}

pub(super) fn run(application: &'static Application, schema: &Schema, path: &Path, name: &str) -> Result<(), String> {
    let entry = application
        .crypto
        .iter()
        .find(|entry| entry.name == name)
        .ok_or("crypto operation not declared in RAL source")?;
    let principal = auth::Auth::load()?.cli().map_err(|e| e.to_string())?;
    let store = secrets::SecretStore::load_from_env()?.ok_or("RAL_SECRET_FILE is required for source crypto")?;
    let (framed, ranges) = read_inputs(entry.input_max).map_err(|e| e.to_string())?;
    let borrowed: Vec<&[u8]> = ranges.iter().map(|&(start, end)| &framed[start..end]).collect();
    let mut connection = Some(open_database(path, false).map_err(|e| e.to_string())?);
    let result = execute(
        entry,
        schema,
        &mut connection,
        principal,
        std::env::var("RAL_HISTORY_GENERATION").ok().as_deref(),
        Some(&store),
        &borrowed,
        None,
    )
    .map_err(|e| e.to_string())?;
    let mut output = std::io::stdout().lock();
    match result {
        Output::Bytes(bytes) if bytes.len() <= entry.output_max => {
            const HEX: &[u8; 16] = b"0123456789abcdef";
            let mut encoded = Vec::with_capacity(bytes.len() * 2 + 1);
            for byte in bytes {
                encoded.push(HEX[(byte >> 4) as usize]);
                encoded.push(HEX[(byte & 15) as usize]);
            }
            encoded.push(b'\n');
            output
                .write_all(&encoded)
                .and_then(|()| output.flush())
                .map_err(|_| "cannot publish public crypto result".into())
        }
        Output::Bool(value) if entry.output_max == 0 => output
            .write_all(if value { b"true\n" } else { b"false\n" })
            .and_then(|()| output.flush())
            .map_err(|_| "cannot publish public crypto result".into()),
        _ => Err("crypto output violated verified source type; refusing to publish".into()),
    }
}
