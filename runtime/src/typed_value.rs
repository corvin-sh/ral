//! Schema-directed values for bounded native ingress, storage and keyed identity.
//! The supplied kind is the only source of field names, variants and bounds.
use crate::{Case, Field, Kind};
use rusqlite::types::{Value as SqlValue, ValueRef};
use serde::de::{DeserializeSeed, Error as _, MapAccess, Visitor};
use serde_json::{Map, Value as Json};
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypedValue {
    Int(i64),
    Bool(bool),
    Enum(usize),
    Decimal(i64),
    BigInt(String),
    Text(String),
    Bytes(Vec<u8>),
    Record(Vec<TypedValue>),
    Sum {
        tag: usize,
        payload: Option<Box<TypedValue>>,
    },
}

struct Seed<'a> {
    kind: &'a Kind,
    binary: bool,
}
struct Fields<'a> {
    fields: &'a [Field],
    binary: bool,
}
struct Sum<'a> {
    cases: &'a [Case],
    binary: bool,
}

impl<'de> DeserializeSeed<'de> for Seed<'_> {
    type Value = TypedValue;
    fn deserialize<D: serde::Deserializer<'de>>(self, decoder: D) -> Result<Self::Value, D::Error> {
        match self.kind {
            Kind::Int { min, max } => {
                let n = i64::deserialize(decoder)?;
                if n < *min || n > *max {
                    return Err(D::Error::custom("integer outside declared range"));
                }
                Ok(TypedValue::Int(n))
            }
            Kind::Bool => Ok(TypedValue::Bool(bool::deserialize(decoder)?)),
            Kind::Enum(cases) => {
                let name = String::deserialize(decoder)?;
                let index = cases
                    .iter()
                    .position(|case| *case == name)
                    .ok_or_else(|| D::Error::custom("unknown enum case"))?;
                Ok(TypedValue::Enum(index))
            }
            Kind::Text { max_bytes } => {
                let value = String::deserialize(decoder)?;
                if value.len() > *max_bytes {
                    return Err(D::Error::custom("text byte bound exceeded"));
                }
                Ok(TypedValue::Text(value))
            }
            Kind::Bytes { max_bytes } => {
                let value = if self.binary {
                    decoder.deserialize_bytes(BytesVisitor { max_bytes: *max_bytes })?
                } else {
                    let encoded = String::deserialize(decoder)?;
                    if encoded.len()
                        > max_bytes
                            .saturating_add(2)
                            .checked_div(3)
                            .unwrap_or(usize::MAX)
                            .saturating_mul(4)
                            .saturating_add(4)
                    {
                        return Err(D::Error::custom("base64 byte bound exceeded"));
                    }
                    use base64::Engine;
                    let value = base64::engine::general_purpose::STANDARD
                        .decode(&encoded)
                        .map_err(D::Error::custom)?;
                    if value.len() > *max_bytes || base64::engine::general_purpose::STANDARD.encode(&value) != encoded {
                        return Err(D::Error::custom("noncanonical or oversized base64 bytes"));
                    }
                    value
                };
                Ok(TypedValue::Bytes(value))
            }
            Kind::Decimal { scale, min, max } => {
                let value = String::deserialize(decoder)?;
                let raw = decimal(&value, *scale).map_err(D::Error::custom)?;
                if raw < *min || raw > *max {
                    return Err(D::Error::custom("decimal outside declared range"));
                }
                Ok(TypedValue::Decimal(raw))
            }
            Kind::BigInt { bits } => {
                let value = String::deserialize(decoder)?;
                check_bigint(&value, *bits).map_err(D::Error::custom)?;
                Ok(TypedValue::BigInt(value))
            }
            Kind::Record { fields, check } => {
                let value = TypedValue::Record(
                    Fields {
                        fields,
                        binary: self.binary,
                    }
                    .deserialize(decoder)?,
                );
                if check.as_ref().is_some_and(|check| !check(&value)) {
                    return Err(D::Error::custom("record invariant violated"));
                }
                Ok(value)
            }
            Kind::Sum(cases) => Sum {
                cases,
                binary: self.binary,
            }
            .deserialize(decoder),
        }
    }
}

use serde::Deserialize;
struct BytesVisitor {
    max_bytes: usize,
}
impl<'de> Visitor<'de> for BytesVisitor {
    type Value = Vec<u8>;
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a bounded CBOR byte string")
    }
    fn visit_bytes<E: serde::de::Error>(self, value: &[u8]) -> Result<Self::Value, E> {
        if value.len() > self.max_bytes {
            return Err(E::custom("byte bound exceeded"));
        }
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(value.len()).map_err(E::custom)?;
        bytes.extend_from_slice(value);
        Ok(bytes)
    }
    fn visit_byte_buf<E: serde::de::Error>(self, bytes: Vec<u8>) -> Result<Self::Value, E> {
        if bytes.len() > self.max_bytes {
            return Err(E::custom("byte bound exceeded"));
        }
        Ok(bytes)
    }
}

impl<'de> DeserializeSeed<'de> for Fields<'_> {
    type Value = Vec<TypedValue>;
    fn deserialize<D: serde::Deserializer<'de>>(self, decoder: D) -> Result<Self::Value, D::Error> {
        decoder.deserialize_map(self)
    }
}
impl<'de> Visitor<'de> for Fields<'_> {
    type Value = Vec<TypedValue>;
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("exact declared record fields")
    }
    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
        let mut slots = Vec::new();
        slots.try_reserve_exact(self.fields.len()).map_err(A::Error::custom)?;
        slots.resize_with(self.fields.len(), || None);
        while let Some(name) = map.next_key::<String>()? {
            let index = self
                .fields
                .iter()
                .position(|field| field.name == name)
                .ok_or_else(|| A::Error::custom("unknown record field"))?;
            if slots[index].is_some() {
                return Err(A::Error::custom("duplicate record field"));
            }
            slots[index] = Some(map.next_value_seed(Seed {
                kind: &self.fields[index].kind,
                binary: self.binary,
            })?);
        }
        slots
            .into_iter()
            .map(|slot| slot.ok_or_else(|| A::Error::custom("missing record field")))
            .collect()
    }
}

impl<'de> DeserializeSeed<'de> for Sum<'_> {
    type Value = TypedValue;
    fn deserialize<D: serde::Deserializer<'de>>(self, decoder: D) -> Result<Self::Value, D::Error> {
        decoder.deserialize_map(self)
    }
}
impl<'de> Visitor<'de> for Sum<'_> {
    type Value = TypedValue;
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("tagged case object")
    }
    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
        let first: String = map.next_key()?.ok_or_else(|| A::Error::custom("missing case"))?;
        if first != "case" {
            return Err(A::Error::custom("case must precede payload"));
        }
        let name: String = map.next_value()?;
        let tag = self
            .cases
            .iter()
            .position(|case| case.name == name)
            .ok_or_else(|| A::Error::custom("unknown case"))?;
        let payload = if let Some(kind) = self.cases[tag].payload {
            let name: String = map.next_key()?.ok_or_else(|| A::Error::custom("missing payload"))?;
            if name != "value" {
                return Err(A::Error::custom("unexpected case member"));
            }
            Some(Box::new(map.next_value_seed(Seed {
                kind,
                binary: self.binary,
            })?))
        } else {
            None
        };
        if map.next_key::<String>()?.is_some() {
            return Err(A::Error::custom("duplicate or extra case member"));
        }
        Ok(TypedValue::Sum { tag, payload })
    }
}

struct Keyed<'a> {
    fields: &'a [Field],
    binary: bool,
}
impl<'de> DeserializeSeed<'de> for Keyed<'_> {
    type Value = (String, Vec<TypedValue>);
    fn deserialize<D: serde::Deserializer<'de>>(self, decoder: D) -> Result<Self::Value, D::Error> {
        decoder.deserialize_map(self)
    }
}
impl<'de> Visitor<'de> for Keyed<'_> {
    type Value = (String, Vec<TypedValue>);
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("exact keyed operation envelope")
    }
    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
        let mut key = None;
        let mut args = None;
        while let Some(name) = map.next_key::<String>()? {
            match name.as_str() {
                "key" if key.is_none() => {
                    let value: String = map.next_value()?;
                    if value.is_empty() || value.len() > 128 {
                        return Err(A::Error::custom("invalid key length"));
                    }
                    key = Some(value);
                }
                "args" if args.is_none() => {
                    args = Some(map.next_value_seed(Fields {
                        fields: self.fields,
                        binary: self.binary,
                    })?)
                }
                "key" | "args" => return Err(A::Error::custom("duplicate envelope member")),
                _ => return Err(A::Error::custom("unknown envelope member")),
            }
        }
        Ok((
            key.ok_or_else(|| A::Error::custom("missing key"))?,
            args.ok_or_else(|| A::Error::custom("missing args"))?,
        ))
    }
}

pub fn decode_keyed_json(body: &[u8], fields: &[Field]) -> Result<(String, Vec<TypedValue>), String> {
    let mut decoder = serde_json::Deserializer::from_slice(body);
    let result = Keyed { fields, binary: false }
        .deserialize(&mut decoder)
        .map_err(|e| e.to_string())?;
    decoder.end().map_err(|e| e.to_string())?;
    Ok(result)
}
pub fn decode_keyed_cbor(body: &[u8], fields: &[Field]) -> Result<(String, Vec<TypedValue>), String> {
    let mut decoder = serde_cbor::de::Deserializer::from_slice(body);
    let result = Keyed { fields, binary: true }
        .deserialize(&mut decoder)
        .map_err(|e| e.to_string())?;
    decoder.end().map_err(|e| e.to_string())?;
    Ok(result)
}
pub fn decode_json(body: &[u8], fields: &[Field]) -> Result<Vec<TypedValue>, String> {
    let mut decoder = serde_json::Deserializer::from_slice(body);
    let value = Fields { fields, binary: false }
        .deserialize(&mut decoder)
        .map_err(|e| e.to_string())?;
    decoder.end().map_err(|e| e.to_string())?;
    Ok(value)
}
pub fn decode_cbor(body: &[u8], fields: &[Field]) -> Result<Vec<TypedValue>, String> {
    let mut decoder = serde_cbor::de::Deserializer::from_slice(body);
    let value = Fields { fields, binary: true }
        .deserialize(&mut decoder)
        .map_err(|e| e.to_string())?;
    decoder.end().map_err(|e| e.to_string())?;
    Ok(value)
}

fn decimal(text: &str, scale: u8) -> Result<i64, String> {
    let digits = text.strip_prefix('-').unwrap_or(text);
    let (whole, fraction) = if scale == 0 {
        (digits, "")
    } else {
        digits.split_once('.').ok_or("fixed decimal requires decimal point")?
    };
    if whole.is_empty()
        || whole.len() > 19
        || whole.len() > 1 && whole.starts_with('0')
        || fraction.len() != usize::from(scale)
        || !whole.bytes().chain(fraction.bytes()).all(|b| b.is_ascii_digit())
        || text.starts_with('-') && whole.bytes().all(|b| b == b'0') && fraction.bytes().all(|b| b == b'0')
    {
        return Err("noncanonical fixed decimal".into());
    }
    let factor = 10_i128.checked_pow(u32::from(scale)).ok_or("invalid decimal scale")?;
    let integer = whole.parse::<i128>().map_err(|_| "decimal integer too large")?;
    let fractional = if fraction.is_empty() {
        0
    } else {
        fraction.parse::<i128>().map_err(|_| "invalid fractional digits")?
    };
    let raw = integer
        .checked_mul(factor)
        .and_then(|n| n.checked_add(fractional))
        .ok_or("decimal overflow")?;
    i64::try_from(if text.starts_with('-') { -raw } else { raw }).map_err(|_| "decimal outside i64".into())
}
fn format_decimal(raw: i64, scale: u8) -> Result<String, String> {
    let factor = 10_i128.checked_pow(u32::from(scale)).ok_or("invalid decimal scale")?;
    let magnitude = (raw as i128).abs();
    if scale == 0 {
        return Ok(raw.to_string());
    }
    Ok(format!(
        "{}{}.{:0width$}",
        if raw < 0 { "-" } else { "" },
        magnitude / factor,
        magnitude % factor,
        width = scale as usize
    ))
}
fn check_bigint(text: &str, bits: usize) -> Result<(), String> {
    let digits = text.strip_prefix('-').unwrap_or(text);
    if bits == 0
        || digits.is_empty()
        || digits.len() > bits.saturating_mul(4).saturating_add(1)
        || digits.len() > 1 && digits.starts_with('0')
        || text == "-0"
        || !digits.bytes().all(|b| b.is_ascii_digit())
    {
        return Err("noncanonical or unbounded big integer".into());
    }
    let count = bits.div_ceil(64);
    let mut limbs = Vec::new();
    limbs
        .try_reserve_exact(count)
        .map_err(|_| "big integer resource failure")?;
    limbs.resize(count, 0u64);
    for digit in digits.bytes() {
        let mut carry = u128::from(digit - b'0');
        for limb in &mut limbs {
            let next = u128::from(*limb) * 10 + carry;
            *limb = next as u64;
            carry = next >> 64;
        }
        if carry != 0 {
            return Err("big integer exceeds declared bits".into());
        }
    }
    if bits % 64 != 0 && limbs[count - 1] >> (bits % 64) != 0 {
        return Err("big integer exceeds declared bits".into());
    }
    Ok(())
}

fn one(value: &TypedValue, kind: &Kind) -> Result<Json, String> {
    match (value, kind) {
        (TypedValue::Int(n), Kind::Int { min, max }) if n >= min && n <= max => Ok(Json::from(*n)),
        (TypedValue::Bool(b), Kind::Bool) => Ok(Json::Bool(*b)),
        (TypedValue::Enum(index), Kind::Enum(cases)) => cases
            .get(*index)
            .map(|s| Json::from(*s))
            .ok_or("invalid enum index".into()),
        (TypedValue::Decimal(raw), Kind::Decimal { scale, min, max }) if raw >= min && raw <= max => {
            Ok(Json::from(format_decimal(*raw, *scale)?))
        }
        (TypedValue::BigInt(value), Kind::BigInt { bits }) => {
            check_bigint(value, *bits)?;
            Ok(Json::from(value.clone()))
        }
        (TypedValue::Text(text), Kind::Text { max_bytes }) if text.len() <= *max_bytes => Ok(Json::from(text.clone())),
        (TypedValue::Bytes(bytes), Kind::Bytes { max_bytes }) if bytes.len() <= *max_bytes => {
            use base64::Engine;
            Ok(Json::from(base64::engine::general_purpose::STANDARD.encode(bytes)))
        }
        (TypedValue::Record(values), Kind::Record { fields, check }) => {
            if check.as_ref().is_some_and(|check| !check(value)) {
                return Err("record invariant violated".into());
            }
            json(fields, values)
        }
        (TypedValue::Sum { tag, payload }, Kind::Sum(cases)) => {
            let case = cases.get(*tag).ok_or("invalid case index")?;
            let mut object = Map::new();
            object.insert("case".into(), Json::from(case.name));
            match (case.payload, payload) {
                (Some(kind), Some(value)) => {
                    object.insert("value".into(), one(value, kind)?);
                }
                (None, None) => (),
                _ => return Err("invalid case payload".into()),
            }
            Ok(Json::Object(object))
        }
        _ => Err("wrong typed value or value outside descriptor bounds".into()),
    }
}
pub fn json(fields: &[Field], values: &[TypedValue]) -> Result<Json, String> {
    if values.len() != fields.len() {
        return Err("record width mismatch".into());
    }
    let mut object = Map::new();
    for (field, value) in fields.iter().zip(values) {
        object.insert(field.name.to_owned(), one(value, &field.kind)?);
    }
    Ok(Json::Object(object))
}

pub fn encode_sql(value: &TypedValue, kind: &Kind) -> Result<SqlValue, String> {
    let encoded = one(value, kind)?;
    Ok(match value {
        TypedValue::Int(n) => SqlValue::Integer(*n),
        TypedValue::Bool(b) => SqlValue::Integer(i64::from(*b)),
        TypedValue::Enum(index) => SqlValue::Integer(*index as i64),
        TypedValue::Decimal(raw) => SqlValue::Integer(*raw),
        TypedValue::Text(text) => SqlValue::Text(text.clone()),
        TypedValue::Bytes(bytes) => SqlValue::Blob(bytes.clone()),
        TypedValue::BigInt(text) => SqlValue::Blob(text.as_bytes().to_vec()),
        TypedValue::Record(_) | TypedValue::Sum { .. } => {
            SqlValue::Blob(serde_json::to_vec(&encoded).map_err(|e| e.to_string())?)
        }
    })
}
pub fn decode_sql(value: ValueRef<'_>, kind: &Kind) -> Result<TypedValue, String> {
    let result = match (kind, value) {
        (Kind::Int { min, max }, ValueRef::Integer(n)) if n >= *min && n <= *max => TypedValue::Int(n),
        (Kind::Bool, ValueRef::Integer(0)) => TypedValue::Bool(false),
        (Kind::Bool, ValueRef::Integer(1)) => TypedValue::Bool(true),
        (Kind::Enum(cases), ValueRef::Integer(n)) if n >= 0 && (n as usize) < cases.len() => {
            TypedValue::Enum(n as usize)
        }
        (Kind::Decimal { min, max, .. }, ValueRef::Integer(n)) if n >= *min && n <= *max => TypedValue::Decimal(n),
        (Kind::Text { max_bytes }, ValueRef::Text(bytes)) if bytes.len() <= *max_bytes => TypedValue::Text(
            std::str::from_utf8(bytes)
                .map_err(|_| "stored invalid UTF-8")?
                .to_owned(),
        ),
        (Kind::Bytes { max_bytes }, ValueRef::Blob(bytes)) if bytes.len() <= *max_bytes => {
            TypedValue::Bytes(bytes.to_vec())
        }
        (Kind::BigInt { bits }, ValueRef::Blob(bytes)) => {
            let text = std::str::from_utf8(bytes).map_err(|_| "invalid stored integer UTF-8")?;
            check_bigint(text, *bits)?;
            TypedValue::BigInt(text.to_owned())
        }
        (Kind::Record { .. } | Kind::Sum(_), ValueRef::Blob(bytes)) => {
            let singleton = [Field {
                name: "item",
                kind: clone_kind(kind),
            }];
            let mut wrapped = Vec::new();
            wrapped
                .try_reserve(bytes.len().saturating_add(9))
                .map_err(|_| "value allocation failed")?;
            wrapped.extend_from_slice(b"{\"item\":");
            wrapped.extend_from_slice(bytes);
            wrapped.push(b'}');
            let value = decode_json(&wrapped, &singleton)?.pop().ok_or("missing stored value")?;
            let canonical = serde_json::to_vec(&one(&value, kind)?).map_err(|e| e.to_string())?;
            if canonical != bytes {
                return Err("noncanonical stored compound value".into());
            }
            value
        }
        _ => return Err("stored value does not match declared kind".into()),
    };
    one(&result, kind)?;
    Ok(result)
}
// Kind contains only static child references, so cloning its shallow descriptor
// does not copy nested schemas or allocate. This is used only for SQL decoding.
fn clone_kind(kind: &Kind) -> Kind {
    match kind {
        Kind::Int { min, max } => Kind::Int { min: *min, max: *max },
        Kind::Bool => Kind::Bool,
        Kind::Enum(cases) => Kind::Enum(cases),
        Kind::Decimal { scale, min, max } => Kind::Decimal {
            scale: *scale,
            min: *min,
            max: *max,
        },
        Kind::BigInt { bits } => Kind::BigInt { bits: *bits },
        Kind::Text { max_bytes } => Kind::Text { max_bytes: *max_bytes },
        Kind::Bytes { max_bytes } => Kind::Bytes { max_bytes: *max_bytes },
        Kind::Record { fields, check } => Kind::Record { fields, check: *check },
        Kind::Sum(cases) => Kind::Sum(cases),
    }
}
pub fn encode_identity(schema: &str, fields: &[Field], values: &[TypedValue]) -> Result<Vec<u8>, String> {
    let canonical = serde_json::to_vec(&json(fields, values)?).map_err(|e| e.to_string())?;
    if schema.len() > u32::MAX as usize || canonical.len() > u32::MAX as usize {
        return Err("identity component exceeds framing length".into());
    }
    let mut output = Vec::new();
    output
        .try_reserve_exact(
            schema
                .len()
                .checked_add(canonical.len())
                .and_then(|n| n.checked_add(16))
                .ok_or("identity length overflow")?,
        )
        .map_err(|_| "identity allocation failure")?;
    output.extend_from_slice(b"RALV1\0");
    output.extend_from_slice(&(schema.len() as u32).to_be_bytes());
    output.extend_from_slice(schema.as_bytes());
    output.extend_from_slice(&(canonical.len() as u32).to_be_bytes());
    output.extend_from_slice(&canonical);
    Ok(output)
}
