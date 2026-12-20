//! Closed, finite, owned collection operations. RAL source selects a fixed
//! operation and nominal bounds; it never supplies a callback or raw Rust.
use serde::de::{DeserializeOwned, DeserializeSeed, Error as _, IgnoredAny, SeqAccess, Visitor};
use serde::Serialize;
use std::io::{self, Write};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Seq,
    Set,
    Map,
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Op {
    Add,
    Remove,
    Find,
    Filter,
    SortAsc,
    SortDesc,
    Group,
    Join,
    Fold,
}

pub struct Spec {
    pub kind: Kind,
    pub op: Op,
    pub key: (i64, i64),
    pub value: Option<(i64, i64)>,
    pub capacity: usize,
    pub args: &'static [i64],
}

struct Limited<T> {
    capacity: usize,
    marker: std::marker::PhantomData<T>,
}
impl<'de, T: serde::Deserialize<'de>> DeserializeSeed<'de> for Limited<T> {
    type Value = Vec<T>;
    fn deserialize<D: serde::Deserializer<'de>>(self, deserializer: D) -> Result<Vec<T>, D::Error> {
        struct Items<T>(usize, std::marker::PhantomData<T>);
        impl<'de, T: serde::Deserialize<'de>> Visitor<'de> for Items<T> {
            type Value = Vec<T>;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(f, "an array of at most {} values", self.0)
            }
            fn visit_seq<A: SeqAccess<'de>>(self, mut access: A) -> Result<Vec<T>, A::Error> {
                let mut items = Vec::new();
                items
                    .try_reserve_exact(access.size_hint().unwrap_or(0).min(self.0))
                    .map_err(A::Error::custom)?;
                while items.len() < self.0 {
                    let Some(item) = access.next_element()? else {
                        return Ok(items);
                    };
                    if items.len() == items.capacity() {
                        let extra = items.capacity().max(1).min(self.0 - items.len());
                        items.try_reserve_exact(extra).map_err(A::Error::custom)?;
                    }
                    items.push(item);
                }
                if access.next_element::<IgnoredAny>()?.is_some() {
                    return Err(A::Error::custom("collection capacity exceeded"));
                }
                Ok(items)
            }
        }
        deserializer.deserialize_seq(Items(self.capacity, std::marker::PhantomData))
    }
}

fn decode<T: DeserializeOwned>(input: &str, capacity: usize, map: bool) -> Result<Vec<T>, String> {
    // The CLI already owns its argument. Restrict its wire size before serde
    // creates any value nodes; whitespace-heavy inputs are rejected as well.
    let per_element = if map { 48 } else { 24 };
    if capacity == 0 || capacity > 4096 || input.len() > capacity * per_element + 64 {
        return Err("collection wire size/capacity exceeded".into());
    }
    let mut decoder = serde_json::Deserializer::from_str(input);
    let items = Limited::<T> {
        capacity,
        marker: std::marker::PhantomData,
    }
    .deserialize(&mut decoder)
    .map_err(|e| format!("collection input: {e}"))?;
    decoder.end().map_err(|e| format!("trailing collection input: {e}"))?;
    Ok(items)
}

fn bound(n: i64, range: (i64, i64)) -> Result<(), String> {
    if n < range.0 || n > range.1 {
        Err("collection value outside nominal range".into())
    } else {
        Ok(())
    }
}

fn emit<T: Serialize>(value: &T) -> Result<(), String> {
    let mut output = io::stdout().lock();
    serde_json::to_writer(&mut output, value).map_err(|e| format!("collection output: {e}"))?;
    writeln!(output).map_err(|e| format!("collection output: {e}"))
}

pub fn run(spec: &Spec, input: &str, right: Option<&str>) -> Result<(), String> {
    if !(1..=4096).contains(&spec.capacity) {
        return Err("invalid collection capacity".into());
    }
    if (spec.op == Op::Join) != right.is_some() {
        return Err("join requires exactly one right collection".into());
    }
    if spec.kind == Kind::Map {
        let value_range = spec.value.ok_or("map requires a value domain")?;
        let mut items: Vec<(i64, i64)> = decode(input, spec.capacity, true)?;
        for &(key, value) in &items {
            bound(key, spec.key)?;
            bound(value, value_range)?;
        }
        items.sort_unstable_by_key(|item| item.0);
        if items.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err("duplicate map key".into());
        }
        match spec.op {
            Op::Add => {
                let &[key, value] = spec.args else {
                    return Err("map add requires key and value".into());
                };
                bound(key, spec.key)?;
                bound(value, value_range)?;
                match items.binary_search_by_key(&key, |item| item.0) {
                    Ok(index) => items[index].1 = value,
                    Err(index) if items.len() < spec.capacity => items.insert(index, (key, value)),
                    Err(_) => return Err("collection capacity exceeded".into()),
                }
                emit(&items)
            }
            Op::Remove | Op::Find | Op::Filter => {
                let &[key] = spec.args else {
                    return Err("map operation requires one key".into());
                };
                bound(key, spec.key)?;
                let found = items.binary_search_by_key(&key, |item| item.0).ok();
                match spec.op {
                    Op::Remove => {
                        if let Some(index) = found {
                            items.remove(index);
                        }
                        emit(&items)
                    }
                    Op::Find => emit(&found.map(|index| items[index].1)),
                    Op::Filter => {
                        items.retain(|item| item.0 == key);
                        emit(&items)
                    }
                    _ => unreachable!(),
                }
            }
            Op::Join => {
                let mut other: Vec<(i64, i64)> = decode(right.unwrap(), spec.capacity, true)?;
                for &(key, value) in &other {
                    bound(key, spec.key)?;
                    bound(value, value_range)?;
                }
                other.sort_unstable_by_key(|item| item.0);
                if other.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                    return Err("duplicate right map key".into());
                }
                let mut joined = Vec::new();
                joined
                    .try_reserve_exact(items.len().min(other.len()))
                    .map_err(|e| e.to_string())?;
                let (mut left, mut right) = (0, 0);
                while left < items.len() && right < other.len() {
                    match items[left].0.cmp(&other[right].0) {
                        std::cmp::Ordering::Less => left += 1,
                        std::cmp::Ordering::Greater => right += 1,
                        std::cmp::Ordering::Equal => {
                            joined.push((items[left].0, items[left].1, other[right].1));
                            left += 1;
                            right += 1;
                        }
                    }
                }
                emit(&joined)
            }
            Op::Fold => {
                let mut sum = 0i64;
                for (_, value) in items {
                    sum = sum.checked_add(value).ok_or("collection fold overflow")?;
                }
                emit(&sum)
            }
            _ => Err("operation unsupported for Map".into()),
        }
    } else {
        if spec.value.is_some() {
            return Err("sequence/set cannot contain map values".into());
        }
        let mut items: Vec<i64> = decode(input, spec.capacity, false)?;
        for &value in &items {
            bound(value, spec.key)?;
        }
        if spec.kind == Kind::Set {
            items.sort_unstable();
            if items.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err("duplicate set element".into());
            }
        }
        match spec.op {
            Op::Add => {
                let &[value] = spec.args else {
                    return Err("add requires one element".into());
                };
                bound(value, spec.key)?;
                if spec.kind == Kind::Set {
                    match items.binary_search(&value) {
                        Ok(_) => (),
                        Err(index) if items.len() < spec.capacity => items.insert(index, value),
                        Err(_) => return Err("collection capacity exceeded".into()),
                    }
                } else if items.len() < spec.capacity {
                    items.push(value);
                } else {
                    return Err("collection capacity exceeded".into());
                }
                emit(&items)
            }
            Op::Remove | Op::Find | Op::Filter => {
                let &[value] = spec.args else {
                    return Err("operation requires one element".into());
                };
                bound(value, spec.key)?;
                let found = items.iter().position(|item| *item == value);
                match spec.op {
                    Op::Remove => {
                        if let Some(index) = found {
                            items.remove(index);
                        }
                        emit(&items)
                    }
                    Op::Find => emit(&found),
                    Op::Filter => {
                        items.retain(|item| *item == value);
                        emit(&items)
                    }
                    _ => unreachable!(),
                }
            }
            Op::SortAsc => {
                if spec.kind != Kind::Seq {
                    return Err("sort requires Seq".into());
                }
                items.sort_unstable();
                emit(&items)
            }
            Op::SortDesc => {
                if spec.kind != Kind::Seq {
                    return Err("sort requires Seq".into());
                }
                items.sort_unstable_by(|a, b| b.cmp(a));
                emit(&items)
            }
            Op::Group => {
                if spec.kind != Kind::Seq {
                    return Err("group requires Seq".into());
                }
                items.sort_unstable();
                let mut groups = Vec::<(i64, usize)>::new();
                groups.try_reserve_exact(items.len()).map_err(|e| e.to_string())?;
                for item in items {
                    if let Some(last) = groups.last_mut().filter(|group| group.0 == item) {
                        last.1 += 1;
                    } else {
                        groups.push((item, 1));
                    }
                }
                emit(&groups)
            }
            Op::Fold => {
                let mut sum = 0i64;
                for value in items {
                    sum = sum.checked_add(value).ok_or("collection fold overflow")?;
                }
                emit(&sum)
            }
            Op::Join => Err("join requires Map with unique keys".into()),
        }
    }
}

// Pure RAL collection values use move-only owned vectors. The checker admits
// concrete inputs and proves each intermediate length and element domain;
// runtime checks remain defense in depth for any future dynamic adapter.
#[derive(serde::Serialize)]
pub struct Seq<const N: usize, T = i64>(pub Vec<T>);
#[derive(serde::Serialize)]
pub struct Set<const N: usize>(pub Vec<i64>);
#[derive(serde::Serialize)]
pub struct Map<const N: usize>(pub Vec<(i64, i64)>);

impl<const N: usize> Seq<N, i64> {
    pub fn from_array<const L: usize>(items: [i64; L]) -> Self {
        assert!(L <= N);
        Self(Vec::from(items))
    }
    pub fn add(mut self, value: i64) -> Self {
        assert!(self.0.len() < N);
        self.0.push(value);
        self
    }
    pub fn remove(mut self, value: i64) -> Self {
        if let Some(i) = self.0.iter().position(|&x| x == value) {
            self.0.remove(i);
        }
        self
    }
    pub fn filter(mut self, value: i64) -> Self {
        self.0.retain(|&x| x == value);
        self
    }
    pub fn sort_asc(mut self) -> Self {
        self.0.sort_unstable();
        self
    }
    pub fn sort_desc(mut self) -> Self {
        self.0.sort_unstable_by(|a, b| b.cmp(a));
        self
    }
    pub fn group<const M: usize>(mut self) -> Map<M> {
        self.0.sort_unstable();
        let mut groups = Vec::<(i64, i64)>::with_capacity(self.0.len().min(M));
        for item in self.0 {
            if let Some(last) = groups.last_mut().filter(|entry| entry.0 == item) {
                last.1 = last.1.checked_add(1).expect("RAL group count fits declared range");
            } else {
                assert!(groups.len() < M, "RAL group exceeds declared output bound");
                groups.push((item, 1));
            }
        }
        Map(groups)
    }
    pub fn find(self, value: i64) -> (i64, i64) {
        self.0.into_iter().find(|&x| x == value).map_or((0, 0), |x| (1, x))
    }
    pub fn fold(self) -> i64 {
        self.0
            .into_iter()
            .try_fold(0i64, |sum, item| sum.checked_add(item))
            .expect("RAL verified fold intermediate")
    }
}

impl<const N: usize> Set<N> {
    pub fn from_array<const L: usize>(items: [i64; L]) -> Self {
        assert!(L <= N);
        let mut values = Vec::from(items);
        values.sort_unstable();
        assert!(!values.windows(2).any(|pair| pair[0] == pair[1]));
        Self(values)
    }
    pub fn add(mut self, value: i64) -> Self {
        match self.0.binary_search(&value) {
            Ok(_) => (),
            Err(i) => {
                assert!(self.0.len() < N);
                self.0.insert(i, value);
            }
        }
        self
    }
    pub fn remove(mut self, value: i64) -> Self {
        if let Ok(i) = self.0.binary_search(&value) {
            self.0.remove(i);
        }
        self
    }
    pub fn filter(mut self, value: i64) -> Self {
        self.0.retain(|&x| x == value);
        self
    }
    pub fn find(self, value: i64) -> (i64, i64) {
        self.0.binary_search(&value).map_or((0, 0), |i| (1, self.0[i]))
    }
    pub fn fold(self) -> i64 {
        self.0
            .into_iter()
            .try_fold(0i64, |sum, item| sum.checked_add(item))
            .expect("RAL verified fold intermediate")
    }
}

impl<const N: usize> Map<N> {
    pub fn from_array<const L: usize>(items: [(i64, i64); L]) -> Self {
        assert!(L <= N);
        let mut values = Vec::from(items);
        values.sort_unstable_by_key(|entry| entry.0);
        assert!(!values.windows(2).any(|pair| pair[0].0 == pair[1].0));
        Self(values)
    }
    pub fn add(mut self, key: i64, value: i64) -> Self {
        match self.0.binary_search_by_key(&key, |entry| entry.0) {
            Ok(i) => self.0[i].1 = value,
            Err(i) => {
                assert!(self.0.len() < N);
                self.0.insert(i, (key, value));
            }
        }
        self
    }
    pub fn remove(mut self, key: i64) -> Self {
        if let Ok(i) = self.0.binary_search_by_key(&key, |entry| entry.0) {
            self.0.remove(i);
        }
        self
    }
    pub fn filter(mut self, key: i64) -> Self {
        self.0.retain(|entry| entry.0 == key);
        self
    }
    pub fn find(self, key: i64) -> (i64, i64) {
        self.0
            .binary_search_by_key(&key, |entry| entry.0)
            .map_or((0, 0), |i| (1, self.0[i].1))
    }
    pub fn fold(self) -> i64 {
        self.0
            .into_iter()
            .try_fold(0i64, |sum, entry| sum.checked_add(entry.1))
            .expect("RAL verified fold intermediate")
    }
    pub fn join<const M: usize, const OUT: usize>(self, other: Map<M>) -> Seq<OUT, (i64, i64, i64)> {
        let mut rows = Vec::with_capacity(self.0.len().min(other.0.len()));
        let (mut left, mut right) = (0, 0);
        while left < self.0.len() && right < other.0.len() {
            match self.0[left].0.cmp(&other.0[right].0) {
                std::cmp::Ordering::Less => left += 1,
                std::cmp::Ordering::Greater => right += 1,
                std::cmp::Ordering::Equal => {
                    assert!(rows.len() < OUT, "RAL join exceeds declared output bound");
                    rows.push((self.0[left].0, self.0[left].1, other.0[right].1));
                    left += 1;
                    right += 1;
                }
            }
        }
        Seq(rows)
    }
}

pub fn emit_pure<T: Serialize>(value: &T) -> Result<(), String> {
    emit(value)
}
