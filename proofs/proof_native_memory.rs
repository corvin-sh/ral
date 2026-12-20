// Standalone probe of the *actual* standard Core host; build this trusted source
// with an isolated temporary Cargo manifest and the repository's pinned ring.
// Output is consumed by ProofNativeMemory.lean, never by the host implementation.
#[allow(dead_code)]
mod host {
    include!("../src/core/host.rs");

    #[derive(Clone, Copy)]
    pub enum Operation {
        Append(i64), Set(i64, i64), Push(i64), Pop, Truncate(i64),
        AppendBytes(i64, i64),
    }

    fn cells<T>(v: &Buffer<T>, tag: impl Fn(&T) -> u64) -> String {
        v.data.iter().map(|x| tag(x).to_string()).collect::<Vec<_>>().join(",")
    }
    fn result(r: R<i64>) -> String {
        match r { Ok(n) => format!("ok:{n}"), Err(e) => format!("err:{e}") }
    }
    fn record(kind: &str, requested: i64, size: usize, op: &str,
              index: i64, value: i64, count: i64, source: &str,
              before: &str, after: &str, physical_before: usize,
              physical_after: usize, limit_before: usize, limit_after: usize,
              frame_before: usize, frame_after: usize, ticks_before: u64,
              ticks_after: u64, output: R<i64>) {
        println!("{kind}\t{requested}\t{size}\t{op}\t{index}\t{value}\t{count}\t{source}\t{before}\t{after}\t{physical_before}\t{physical_after}\t{limit_before}\t{limit_after}\t{frame_before}\t{frame_after}\t{ticks_before}\t{ticks_after}\t{}", result(output));
    }

    pub fn construct(kind: &str, cap: i64, item_bytes: usize) {
        let made = if kind == "bytes" {
            bytes(cap).map(|v| (v.limit, v.data.capacity()))
        } else if item_bytes == 0 {
            seq::<()>(cap).map(|v| (v.limit, v.data.capacity()))
        } else {
            seq::<u16>(cap).map(|v| (v.limit, v.data.capacity()))
        };
        let (output, actual_limit, actual_physical) = match made {
            Ok((limit, physical)) => (Ok(limit as i64), limit, physical),
            Err(err) => (Err(err), 0, 0),
        };
        record(kind, cap, item_bytes, "create", 0, 0, 0, "", "", "", 0,
               actual_physical, 0, actual_limit, 7919, 7919, 0, 0, output);
    }

    pub fn byte_case(limit: i64, initial: &[u8], op: Operation,
                     source: &[u8], force_tick_failure: bool) {
        let mut v = bytes(limit).expect("valid byte capacity");
        for &x in initial { append_to(&mut v, x).expect("seed within limit"); }
        let frame = [7_u8, 41, 229];
        let frame_before = frame.iter().fold(0usize, |n, &x| n * 256 + usize::from(x));
        let before = cells(&v, |&x| u64::from(x));
        let capacity_before = v.data.capacity();
        let limit_before = v.limit;
        let steps = STEPS.load(Ordering::Relaxed);
        if force_tick_failure { STEPS.store(MAX_STEPS, Ordering::Relaxed); }
        let ticks_before = STEPS.load(Ordering::Relaxed);
        let (name, index, value, count, outcome) = match op {
            Operation::Append(x) => ("append", 0, x, 0, append_to(&mut v, x as u8)),
            Operation::Set(i, x) => ("set", i, x, 0, set_at(&mut v, i, x as u8)),
            Operation::Push(x) => ("push", 0, x, 0, push_to(&mut v, x)),
            Operation::Pop => ("pop", 0, 0, 0, pop(&mut v).map(i64::from)),
            Operation::Truncate(n) => ("truncate", n, 0, 0, truncate(&mut v, n)),
            Operation::AppendBytes(start, count) => ("appendBytes", start, 0, count,
                append_bytes_to(&mut v, source, start, count)),
        };
        let ticks_after = STEPS.load(Ordering::Relaxed);
        if force_tick_failure { STEPS.store(steps, Ordering::Relaxed); }
        let frame_after = frame.iter().fold(0usize, |n, &x| n * 256 + usize::from(x));
        record("bytes", limit, 1, name, index, value, count,
               &source.iter().map(u8::to_string).collect::<Vec<_>>().join(","),
               &before, &cells(&v, |&x| u64::from(x)), capacity_before,
               v.data.capacity(), limit_before, v.limit, frame_before,
               frame_after, ticks_before, ticks_after, outcome);
    }

    pub fn signed_case(initial: &[i64], op: Operation) {
        let mut v = seq::<i64>(4).expect("valid signed sequence");
        for &x in initial { append_to(&mut v, x).expect("seed within limit"); }
        // Signed values must be written as signed decimal, not as pointer bits.
        let signed_before = v.data.iter().map(i64::to_string).collect::<Vec<_>>().join(",");
        let physical_before = v.data.capacity();
        let ticks_before = STEPS.load(Ordering::Relaxed);
        let (name, index, value, output) = match op {
            Operation::Append(x) => ("append", 0, x, append_to(&mut v, x)),
            Operation::Set(i, x) => ("set", i, x, set_at(&mut v, i, x)),
            Operation::Pop => ("pop", 0, 0, pop(&mut v)),
            _ => panic!("unsupported signed primitive"),
        };
        let ticks_after = STEPS.load(Ordering::Relaxed);
        let signed_after = v.data.iter().map(i64::to_string).collect::<Vec<_>>().join(",");
        record("seq", 4, std::mem::size_of::<i64>(), name, index, value, 0, "",
               &signed_before, &signed_after, physical_before, v.data.capacity(),
               4, v.limit, 7919, 7919, ticks_before, ticks_after, output);
    }

    // Exercise destructors in the real host, independently of the model's
    // tracing policy. No comparison of freed pointers or padding bytes.
    pub fn lifetime_case() {
        use std::cell::Cell;
        struct Stamp<'a>(&'a Cell<u32>, u32);
        impl Drop for Stamp<'_> {
            fn drop(&mut self) {
                let seen = self.0.get();
                assert_eq!(seen & self.1, 0);
                self.0.set(seen | self.1);
            }
        }
        let dropped = Cell::new(0);
        let run = || -> R<()> {
            let mut list = seq::<Stamp>(2)?;
            append_to(&mut list, Stamp(&dropped, 1))?;
            append_to(&mut list, Stamp(&dropped, 2))?;
            set_at(&mut list, 0, Stamp(&dropped, 4))?;
            assert_eq!(dropped.get(), 1);
            let held = pop(&mut list)?;
            truncate(&mut list, 0)?;
            assert_eq!(dropped.get(), 5);
            append_to(&mut list, held)?;
            assert_eq!(dropped.get(), 5);
            set_at(&mut list, 2, Stamp(&dropped, 8))?;
            Ok(())
        };
        assert_eq!(run().unwrap_err(), "bounds: index out of range");
        assert_eq!(dropped.get(), 15);
    }

    // Actual typed addresses, not raw padding bytes. Deliberately overflow
    // the requested capacity, which rejects before any large OS allocation.
    pub fn physical_case() {
        struct Item { flag: bool, payload: Option<(i64, i64)> }
        let mut v = seq::<Item>(9).unwrap();
        for index in 0..9 {
            append_to(&mut v, Item { flag: index % 2 == 0, payload: Some((index, -index)) }).unwrap();
            let base = v.data.as_ptr() as usize;
            for (i, x) in v.data.iter().enumerate() {
                let ptr = std::ptr::from_ref(x) as usize;
                assert_eq!(ptr, base + i * std::mem::size_of::<Item>());
                assert_eq!(ptr % std::mem::align_of::<Item>(), 0);
                assert_eq!(std::ptr::from_ref(&x.payload) as usize, ptr + std::mem::offset_of!(Item, payload));
                assert_eq!(x.flag, i % 2 == 0);
                assert_eq!(x.payload, Some((i as i64, -(i as i64))));
            }
            assert_eq!(at(&v, index + 1).err().as_deref(), Some("bounds: index out of range"));
        }
        let prior = (v.data.as_ptr(), v.data.capacity(), v.data.len());
        assert_eq!(grow(&mut v.data, usize::MAX).unwrap_err(), "resource: allocation failed");
        assert_eq!(prior, (v.data.as_ptr(), v.data.capacity(), v.data.len()));
        assert!(v.data.iter().enumerate().all(|(i,x)| x.payload == Some((i as i64, -(i as i64)))));
    }

    pub fn zero_case(limit: i64, initial: usize, append: bool) {
        let mut v = seq::<()>(limit).expect("valid zero-sized capacity");
        for _ in 0..initial { append_to(&mut v, ()).expect("seed within limit"); }
        let before = cells(&v, |_| 0);
        let old_capacity = v.data.capacity();
        let ticks_before = STEPS.load(Ordering::Relaxed);
        let (name, output) = if append {
            ("append", append_to(&mut v, ()))
        } else {
            ("pop", pop(&mut v).map(|_| 0))
        };
        let ticks_after = STEPS.load(Ordering::Relaxed);
        record("seq", limit, 0, name, 0, 0, 0, "", &before,
               &cells(&v, |_| 0), old_capacity, v.data.capacity(), v.limit, v.limit,
               7919, 7919, ticks_before, ticks_after, output);
    }

    pub fn owned_case(name: &str, initial: &[u8], index: i64, item: i64) {
        let mut v = bytes(4).expect("capacity");
        for &x in initial { append_to(&mut v, x).expect("seed"); }
        let frame = [7_u8, 41, 229];
        let before = cells(&v, |&x| u64::from(x));
        let old_capacity = v.data.capacity();
        let ticks_before = STEPS.load(Ordering::Relaxed);
        let outcome = match name {
            "append" => append(v, item as u8),
            "push" => push(v, item),
            "set" => replace(v, index, item as u8),
            _ => panic!("unknown owned primitive"),
        };
        let ticks_after = STEPS.load(Ordering::Relaxed);
        match outcome {
            Ok(v) => record("bytes", 4, 1, name, index, item, 0, "", &before,
                &cells(&v, |&x| u64::from(x)), old_capacity, v.data.capacity(),
                4, v.limit, frame.iter().fold(0usize, |n, &x| n * 256 + usize::from(x)),
                frame.iter().fold(0usize, |n, &x| n * 256 + usize::from(x)), ticks_before,
                ticks_after, length(&v).map_err(|e| e.to_string())),
            // Owned failure consumes its Buffer; only a caller with exclusive
            // &mut can observe preservation. The error priority is checkable.
            Err(e) => {
                let expected = match name {
                    "append" => "resource: sequence capacity exhausted",
                    "push" if !(0..=255).contains(&item) => "bounds: byte outside 0..255",
                    "push" => "resource: byte builder capacity exhausted",
                    "set" if index < 0 => "bounds: negative index",
                    "set" => "bounds: index out of range",
                    _ => unreachable!(),
                };
                assert_eq!(e, expected, "owned first-error priority");
            }
        }
    }
}

fn main() {
    use host::Operation::*;
    host::physical_case();
    host::lifetime_case();
    for (kind, cap, size) in [
        ("bytes", -1, 1), ("bytes", 0, 1), ("bytes", 67_108_865, 1),
        ("seq", -1, 2), ("seq", 0, 2), ("seq", 33_554_433, 2),
        ("seq", 67_108_864, 0), ("seq", 67_108_865, 0),
    ] { host::construct(kind, cap, size); }
    let source = [10_u8, 20, 30];
    host::byte_case(0, &[], Append(8), &source, false);
    host::byte_case(2, &[5], Append(8), &source, false);
    host::byte_case(2, &[5], Set(0, 8), &source, false);
    host::byte_case(2, &[5], Set(-1, 8), &source, false);
    host::byte_case(2, &[5], Set(1, 8), &source, false);
    host::byte_case(1, &[5], Push(-1), &source, false);
    host::byte_case(1, &[5], Push(256), &source, false);
    host::byte_case(1, &[5], Push(7), &source, false);
    host::byte_case(2, &[5], Push(7), &source, false);
    host::byte_case(0, &[], Pop, &source, false);
    host::byte_case(2, &[5, 6], Pop, &source, false);
    host::byte_case(2, &[5, 6], Truncate(1), &source, false);
    host::byte_case(2, &[5, 6], Truncate(-1), &source, false);
    host::byte_case(2, &[5, 6], Truncate(3), &source, false);
    host::byte_case(2, &[5], AppendBytes(0, 2), &source, false);
    host::byte_case(4, &[5], AppendBytes(1, 2), &source, false);
    host::byte_case(1, &[5], AppendBytes(3, 0), &source, false);
    host::byte_case(1, &[5], AppendBytes(4, 0), &source, false);
    host::byte_case(1, &[5], AppendBytes(-1, -1), &source, false);
    host::byte_case(1, &[5], AppendBytes(4, -1), &source, false);
    host::byte_case(1, &[5], AppendBytes(2, 2), &source, false);
    host::byte_case(1, &[5], AppendBytes(0, 0), &source, false);
    host::byte_case(4, &[5], AppendBytes(0, 2), &source, true);
    host::zero_case(0, 0, true);
    host::zero_case(2, 1, true);
    host::zero_case(1, 1, true);
    host::zero_case(1, 1, false);
    host::signed_case(&[-5], Append(-9));
    host::signed_case(&[-5], Set(0, -9));
    host::signed_case(&[-5], Pop);
    host::owned_case("append", &[5], 0, 8);
    host::owned_case("push", &[5], 0, 8);
    host::owned_case("set", &[5], 0, 8);
    host::owned_case("append", &[5, 6, 7, 8], 0, 9);
    host::owned_case("push", &[5, 6, 7, 8], 0, -1);
    host::owned_case("push", &[5, 6, 7, 8], 0, 9);
    host::owned_case("set", &[5], -1, 8);
    host::owned_case("set", &[5], 1, 8);
}
