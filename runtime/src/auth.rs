use super::{Failure, Principal};
use serde::Deserialize;
use std::collections::HashSet;
use std::fs::File;
use std::io::Read;
use std::path::Path;
use subtle::ConstantTimeEq;
use tiny_http::Header;
use zeroize::Zeroize;

const AUTH_FILE_LIMIT: u64 = 64 * 1024;
// Operator-provisioned tokens are 32..=256 printable, non-whitespace ASCII bytes.
const TOKEN_MIN: usize = 32;
const TOKEN_MAX: usize = 256;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Config {
    credentials: Vec<Credential>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Credential {
    token: String,
    subject: i64,
    #[serde(default)]
    tenant: Option<i64>,
    #[serde(default)]
    role: Option<i64>,
    #[serde(default)]
    expires: Option<i64>,
}

struct StoredCredential {
    bytes: [u8; TOKEN_MAX + 2],
    subject: i64,
    tenant: Option<i64>,
    role: i64,
    expires: Option<i64>,
    digest: [u8; 32],
}
impl Drop for StoredCredential {
    fn drop(&mut self) {
        zeroize::Zeroize::zeroize(&mut self.bytes);
    }
}

pub(super) struct Auth {
    credentials: Vec<StoredCredential>,
}

fn valid_token(token: &str) -> bool {
    (TOKEN_MIN..=TOKEN_MAX).contains(&token.len()) && token.bytes().all(|byte| (b'!'..=b'~').contains(&byte))
}

impl Auth {
    pub(super) fn parse(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() > AUTH_FILE_LIMIT as usize {
            return Err("invalid RAL_AUTH_FILE: credential file exceeds 65536 bytes".into());
        }
        // Derive-based deserialization rejects duplicate keys, missing keys, wrong types
        // and unknown fields; never include its input-bearing error text in diagnostics.
        let config: Config = serde_json::from_slice(bytes)
            .map_err(|_| "invalid RAL_AUTH_FILE: expected strict credential JSON".to_owned())?;
        if config.credentials.is_empty() {
            return Err("invalid RAL_AUTH_FILE: no credentials".into());
        }
        let mut seen = HashSet::new();
        for credential in &config.credentials {
            if credential.subject < 0
                || credential.tenant.is_some_and(|tenant| tenant < 0)
                || (credential.tenant.is_none() && (credential.role.is_some() || credential.expires.is_some()))
                || credential.role.is_some_and(|role| role < 0)
                || credential.expires.is_some_and(|expiry| expiry <= 0)
                || !valid_token(&credential.token)
                || !seen.insert(&credential.token)
            {
                return Err("invalid RAL_AUTH_FILE: invalid or duplicate credential".into());
            }
        }
        drop(seen);
        let credentials = config
            .credentials
            .into_iter()
            .map(|mut credential| {
                let mut bytes = [0; TOKEN_MAX + 2];
                bytes[..credential.token.len()].copy_from_slice(credential.token.as_bytes());
                bytes[TOKEN_MAX..].copy_from_slice(&(credential.token.len() as u16).to_le_bytes());
                let digest = super::security::hash(credential.token.as_bytes());
                credential.token.zeroize();
                StoredCredential {
                    bytes,
                    subject: credential.subject,
                    tenant: credential.tenant,
                    role: credential.role.unwrap_or(0),
                    expires: credential.expires,
                    digest,
                }
            })
            .collect();
        Ok(Self { credentials })
    }

    pub(super) fn load() -> Result<Self, String> {
        let path = std::env::var_os("RAL_AUTH_FILE").ok_or("RAL_AUTH_FILE is required for a protected program")?;
        Self::read_file(Path::new(&path))
    }

    pub(super) fn read_file(path: &Path) -> Result<Self, String> {
        let file = File::open(path).map_err(|_| "cannot open RAL_AUTH_FILE".to_owned())?;
        let metadata = file.metadata().map_err(|_| "cannot inspect RAL_AUTH_FILE".to_owned())?;
        if !metadata.is_file() {
            return Err("RAL_AUTH_FILE must be a regular file".into());
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            if metadata.permissions().mode() & 0o077 != 0 {
                return Err("RAL_AUTH_FILE must exclude group and other access".into());
            }
        }
        if metadata.len() > AUTH_FILE_LIMIT {
            return Err("invalid RAL_AUTH_FILE: credential file exceeds 65536 bytes".into());
        }
        let mut bytes = Vec::with_capacity(metadata.len() as usize);
        if file.take(AUTH_FILE_LIMIT + 1).read_to_end(&mut bytes).is_err() {
            bytes.zeroize();
            return Err("cannot read RAL_AUTH_FILE".to_owned());
        }
        let parsed = Self::parse(&bytes);
        bytes.zeroize();
        parsed
    }

    fn subject(&self, token: &str) -> Result<Principal, Failure> {
        if !valid_token(token) {
            return Err(unauthorized());
        }
        // Compare identical fixed-width buffers with RustCrypto subtle's
        // supported ConstantTimeEq API; parsing/routing have no timing claim.
        let mut candidate = [0u8; TOKEN_MAX + 2];
        candidate[..token.len()].copy_from_slice(token.as_bytes());
        candidate[TOKEN_MAX..].copy_from_slice(&(token.len() as u16).to_le_bytes());
        let mut principal = None;
        for credential in &self.credentials {
            if bool::from(candidate.as_slice().ct_eq(credential.bytes.as_slice())) {
                principal = Some(match credential.tenant {
                    Some(tenant) => Principal::Scoped {
                        subject: credential.subject,
                        tenant,
                        role: credential.role,
                        expires: credential.expires,
                        digest: credential.digest,
                    },
                    None => Principal::Subject(credential.subject),
                });
            }
        }
        candidate.zeroize();
        principal
            .or_else(|| {
                if token.starts_with("ral_") {
                    Some(Principal::Session(super::security::hash(token.as_bytes())))
                } else if token.starts_with("cap_") {
                    Some(Principal::Capability(super::security::hash(token.as_bytes())))
                } else {
                    None
                }
            })
            .ok_or_else(unauthorized)
    }

    pub(super) fn cli(&self) -> Result<Principal, Failure> {
        let mut token = std::env::var("RAL_AUTH_TOKEN").map_err(|_| unauthorized())?;
        let subject = self.subject(&token);
        token.zeroize();
        subject
    }

    fn bearer<'a>(&self, values: impl IntoIterator<Item = &'a str>) -> Result<Principal, Failure> {
        let mut value = None;
        for header in values {
            if value.replace(header).is_some() {
                return Err(unauthorized());
            }
        }
        let token = value
            .and_then(|header| header.strip_prefix("Bearer "))
            .ok_or_else(unauthorized)?;
        self.subject(token)
    }

    pub(super) fn http(&self, headers: &[Header]) -> Result<Principal, Failure> {
        self.bearer(
            headers
                .iter()
                .filter(|header| header.field.equiv("Authorization"))
                .map(|header| header.value.as_str()),
        )
    }

    /// Hyper/other HTTP adapters must pass every header occurrence (including
    /// duplicates); invalid UTF-8 header values are rejected before calling.
    #[allow(dead_code)] // entry point for HTTP adapters other than tiny_http
    pub(super) fn http_pairs<'a>(
        &self,
        headers: impl IntoIterator<Item = (&'a str, &'a str)>,
    ) -> Result<Principal, Failure> {
        self.bearer(
            headers
                .into_iter()
                .filter(|(name, _)| name.eq_ignore_ascii_case("Authorization"))
                .map(|(_, value)| value),
        )
    }
}

fn unauthorized() -> Failure {
    Failure::new(401, "unauthorized", "valid bearer credential required")
}

// Credential length is encoded in the fixed-width comparison above. Auth
// authorization still has database, clock and transport timing dependencies.
