//! Trusted adapters only. These types are not RAL values and have no Debug,
//! Display, Serialize or ordinary response conversion. The operator controls
//! named secret lookup; application source cannot obtain or print key material.
use ring::{
    aead, digest, hmac, pbkdf2,
    rand::{SecureRandom, SystemRandom},
    signature::{Ed25519KeyPair, KeyPair, UnparsedPublicKey, ED25519},
};
use serde::Deserialize;
use std::{collections::HashMap, fs::File, io::Read, num::NonZeroU32, path::Path};
use subtle::ConstantTimeEq;
use zeroize::Zeroize;

pub(crate) struct Secret(Vec<u8>);
impl Drop for Secret {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}
impl Secret {
    pub(super) fn bytes(&self) -> &[u8] {
        &self.0
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct SecretConfig {
    secrets: Vec<NamedSecret>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct NamedSecret {
    name: String,
    value: String,
}

pub(crate) struct SecretStore {
    entries: HashMap<String, Secret>,
}
impl SecretStore {
    pub(crate) fn load_from_env() -> Result<Option<Self>, &'static str> {
        match std::env::var_os("RAL_SECRET_FILE") {
            Some(path) => Self::load(Path::new(&path)).map(Some),
            None => Ok(None),
        }
    }
    pub(crate) fn load(path: &Path) -> Result<Self, &'static str> {
        let file = File::open(path).map_err(|_| "cannot open RAL_SECRET_FILE")?;
        let metadata = file.metadata().map_err(|_| "cannot inspect RAL_SECRET_FILE")?;
        if !metadata.is_file() || metadata.len() > 64 * 1024 {
            return Err("invalid RAL_SECRET_FILE");
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            if metadata.permissions().mode() & 0o077 != 0 {
                return Err("RAL_SECRET_FILE must exclude group and other access");
            }
        }
        let mut input = Vec::with_capacity(metadata.len() as usize);
        if file.take(64 * 1024 + 1).read_to_end(&mut input).is_err() {
            input.zeroize();
            return Err("cannot read RAL_SECRET_FILE");
        }
        if input.len() > 64 * 1024 {
            input.zeroize();
            return Err("invalid RAL_SECRET_FILE");
        }
        let mut parsed: SecretConfig = match serde_json::from_slice(&input) {
            Ok(parsed) => parsed,
            Err(_) => {
                input.zeroize();
                return Err("invalid RAL_SECRET_FILE");
            }
        };
        input.zeroize();
        let mut names = std::collections::HashSet::new();
        let valid = parsed.secrets.iter().all(|entry| {
            !entry.name.is_empty()
                && entry.name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                && !entry.value.is_empty()
                && entry.value.len() <= 4096
                && (entry.name != "storage_link_key" || entry.value.len() >= 32)
                && names.insert(entry.name.as_str())
        });
        drop(names);
        if !valid {
            for entry in &mut parsed.secrets {
                entry.value.zeroize();
            }
            return Err("invalid RAL_SECRET_FILE");
        }
        let entries = parsed
            .secrets
            .into_iter()
            .map(|entry| (entry.name, Secret(entry.value.into_bytes())))
            .collect();
        Ok(Self { entries })
    }
    // The name is a compiler/operator-known literal, never untrusted input.
    pub(crate) fn lookup(&self, name: &'static str) -> Option<&Secret> {
        self.entries.get(name)
    }
}

pub(crate) fn random<const N: usize>() -> Result<[u8; N], &'static str> {
    let mut output = [0; N];
    SystemRandom::new()
        .fill(&mut output)
        .map_err(|_| "secure randomness unavailable")?;
    Ok(output)
}
pub(super) fn random_secret(size: usize) -> Result<Secret, &'static str> {
    let mut bytes = vec![0; size];
    if SystemRandom::new().fill(&mut bytes).is_err() {
        bytes.zeroize();
        return Err("secure randomness unavailable");
    }
    Ok(Secret(bytes))
}
pub(crate) fn sha256(input: &[u8]) -> [u8; 32] {
    let mut output = [0; 32];
    output.copy_from_slice(digest::digest(&digest::SHA256, input).as_ref());
    output
}
pub(crate) fn mac(key: &Secret, message: &[u8]) -> [u8; 32] {
    let mut output = [0; 32];
    output.copy_from_slice(hmac::sign(&hmac::Key::new(hmac::HMAC_SHA256, &key.0), message).as_ref());
    output
}
pub(crate) fn verify_mac(key: &Secret, message: &[u8], tag: &[u8]) -> bool {
    hmac::verify(&hmac::Key::new(hmac::HMAC_SHA256, &key.0), message, tag).is_ok()
}
pub(crate) fn sign(seed: &Secret, message: &[u8]) -> Result<([u8; 32], [u8; 64]), &'static str> {
    let seed: [u8; 32] = seed.0.as_slice().try_into().map_err(|_| "invalid signing key")?;
    let pair = Ed25519KeyPair::from_seed_unchecked(&seed).map_err(|_| "invalid signing key")?;
    let mut public = [0; 32];
    public.copy_from_slice(pair.public_key().as_ref());
    let mut signature = [0; 64];
    signature.copy_from_slice(pair.sign(message).as_ref());
    Ok((public, signature))
}
pub(crate) fn verify_signature(public: &[u8], message: &[u8], signature: &[u8]) -> bool {
    UnparsedPublicKey::new(&ED25519, public)
        .verify(message, signature)
        .is_ok()
}
pub(crate) fn seal(key: &Secret, plaintext: &[u8], associated: &[u8]) -> Result<Vec<u8>, &'static str> {
    let unbound = aead::UnboundKey::new(&aead::AES_256_GCM, &key.0).map_err(|_| "invalid encryption key")?;
    // AES-GCM requires a distinct 96-bit nonce per key: this randomized scheme
    // relies on bounded use per key and the OS RNG, not on deterministic uniqueness.
    let nonce = random::<12>()?;
    let mut ciphertext = Vec::with_capacity(plaintext.len() + aead::AES_256_GCM.tag_len());
    ciphertext.extend_from_slice(plaintext);
    if aead::LessSafeKey::new(unbound)
        .seal_in_place_append_tag(
            aead::Nonce::assume_unique_for_key(nonce),
            aead::Aad::from(associated),
            &mut ciphertext,
        )
        .is_err()
    {
        ciphertext.zeroize();
        return Err("encryption failed");
    }
    let length = ciphertext.len();
    ciphertext.resize(length + nonce.len(), 0);
    ciphertext.copy_within(..length, nonce.len());
    ciphertext[..nonce.len()].copy_from_slice(&nonce);
    Ok(ciphertext)
}
pub(crate) fn open(key: &Secret, ciphertext: &[u8], associated: &[u8]) -> Result<Secret, &'static str> {
    if ciphertext.len() < 12 + aead::AES_256_GCM.tag_len() {
        return Err("invalid ciphertext");
    }
    let unbound = aead::UnboundKey::new(&aead::AES_256_GCM, &key.0).map_err(|_| "invalid encryption key")?;
    let mut nonce = [0; 12];
    nonce.copy_from_slice(&ciphertext[..12]);
    let mut data = ciphertext[12..].to_vec();
    let plaintext_len = match aead::LessSafeKey::new(unbound).open_in_place(
        aead::Nonce::assume_unique_for_key(nonce),
        aead::Aad::from(associated),
        &mut data,
    ) {
        Ok(plaintext) => plaintext.len(),
        Err(_) => {
            data.zeroize();
            return Err("authentication failed");
        }
    };
    data.truncate(plaintext_len);
    Ok(Secret(data))
}

pub(crate) struct PasswordHash {
    salt: [u8; 16],
    derived: [u8; 32],
}
impl Drop for PasswordHash {
    fn drop(&mut self) {
        self.derived.zeroize();
    }
}
impl PasswordHash {
    pub(super) fn to_bytes(&self) -> [u8; 48] {
        let mut encoded = [0; 48];
        encoded[..16].copy_from_slice(&self.salt);
        encoded[16..].copy_from_slice(&self.derived);
        encoded
    }
    pub(super) fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != 48 {
            return None;
        }
        let mut salt = [0; 16];
        let mut derived = [0; 32];
        salt.copy_from_slice(&bytes[..16]);
        derived.copy_from_slice(&bytes[16..]);
        Some(Self { salt, derived })
    }
}
pub(crate) fn password_hash(password: &Secret) -> Result<PasswordHash, &'static str> {
    let salt = random::<16>()?;
    let mut derived = [0; 32];
    pbkdf2::derive(
        pbkdf2::PBKDF2_HMAC_SHA256,
        NonZeroU32::new(600_000).unwrap(),
        &salt,
        &password.0,
        &mut derived,
    );
    Ok(PasswordHash { salt, derived })
}
pub(crate) fn password_verify(password: &Secret, stored: &PasswordHash) -> bool {
    pbkdf2::verify(
        pbkdf2::PBKDF2_HMAC_SHA256,
        NonZeroU32::new(600_000).unwrap(),
        &stored.salt,
        &password.0,
        &stored.derived,
    )
    .is_ok()
}
// Only the fixed-size digest comparison is constant-time under subtle's
// backend contract. Length, parsing, routing and the service are not.
pub(crate) fn secret_equal(a: &Secret, b: &Secret) -> bool {
    if a.0.len() != b.0.len() {
        return false;
    }
    bool::from(a.0.as_slice().ct_eq(b.0.as_slice()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn established_crypto_rejects_tampering_and_wrong_secrets() {
        let mac_key = Secret(b"this is a private secret with enough entropy from a real operator".to_vec());
        let other = Secret(b"different private secret of similar sufficient length, operator".to_vec());
        let tag = mac(&mac_key, b"tenant=10;object=7");
        assert!(verify_mac(&mac_key, b"tenant=10;object=7", &tag));
        assert!(!verify_mac(&mac_key, b"tenant=20;object=7", &tag));
        assert!(!verify_mac(&other, b"tenant=10;object=7", &tag));
        assert!(!secret_equal(&mac_key, &other));
        assert!(secret_equal(&mac_key, &mac_key));
        assert_eq!(
            sha256(b"abc"),
            [
                0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23, 0xb0,
                0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad
            ]
        );
        assert_ne!(random::<32>().unwrap(), random::<32>().unwrap());
        let seed = Secret(random::<32>().unwrap().to_vec());
        let (public, signature) = sign(&seed, b"tenant=10").unwrap();
        assert!(verify_signature(&public, b"tenant=10", &signature));
        assert!(!verify_signature(&public, b"tenant=20", &signature));
        let key = Secret(random::<32>().unwrap().to_vec());
        let ciphertext = seal(&key, b"private payload", b"tenant=10").unwrap();
        let decrypted = open(&key, &ciphertext, b"tenant=10").unwrap();
        assert_eq!(decrypted.0.as_slice(), b"private payload");
        assert!(open(&key, &ciphertext, b"tenant=20").is_err());
        let mut modified = ciphertext;
        *modified.last_mut().unwrap() ^= 1;
        assert!(open(&key, &modified, b"tenant=10").is_err());
        let password = Secret(b"correct horse battery staple".to_vec());
        let wrong = Secret(b"not the password".to_vec());
        let stored = password_hash(&password).unwrap();
        assert!(password_verify(&password, &stored));
        assert!(!password_verify(&wrong, &stored));
    }

    #[test]
    fn operator_secret_lookup_is_named_private_and_diagnostic_free() {
        use std::io::Write;
        let path = std::env::temp_dir().join(format!(
            "ral-secret-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let marker = "PRIVATE_OPERATOR_KEY_123456789_ABCDEFGHIJ";
        let mut file = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
            .unwrap();
        write!(
            file,
            "{{\"secrets\":[{{\"name\":\"storage_link_key\",\"value\":\"{marker}\"}}]}}"
        )
        .unwrap();
        drop(file);
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o600)).unwrap();
        }
        let secrets = SecretStore::load(&path).expect("private secret file rejected");
        let key = secrets.lookup("storage_link_key").expect("declared secret missing");
        assert!(secrets.lookup("undeclared_key").is_none());
        assert!(verify_mac(key, b"tenant=9", &mac(key, b"tenant=9")));
        std::fs::write(&path, format!("{{\"secrets\":[{{\"name\":\"storage_link_key\",\"value\":\"{marker}\"}},{{\"name\":\"storage_link_key\",\"value\":\"{marker}\"}}]}}")).unwrap();
        let error = SecretStore::load(&path).err().expect("duplicate secret admitted");
        assert!(!error.contains(marker));
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o644)).unwrap();
            assert!(SecretStore::load(&path).is_err());
        }
        std::fs::remove_file(path).unwrap();
    }
}
