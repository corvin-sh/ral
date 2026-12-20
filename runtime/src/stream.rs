//! One-owner bounded transfer. Neither the buffer nor its borrows can outlive
//! the transfer. An accepted byte count is not a delivery acknowledgement.
use crate::scope::RequestScope;
use std::io::{self, Read, Write};
use std::sync::atomic::{AtomicBool, Ordering};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counts {
    pub read: u64,
    pub accepted: u64,
}

pub struct OwnedTransfer<R: Read, W: Write> {
    reader: R,
    writer: W,
    buffer: Vec<u8>,
    start: usize,
    end: usize,
    eof: bool,
    counts: Counts,
}

impl<R: Read, W: Write> OwnedTransfer<R, W> {
    pub fn new(reader: R, writer: W, capacity: usize) -> io::Result<Self> {
        if !(1..=65_536).contains(&capacity) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "stream capacity must be between 1 and 65536 bytes",
            ));
        }
        let mut buffer = Vec::new();
        buffer
            .try_reserve_exact(capacity)
            .map_err(|e| io::Error::new(io::ErrorKind::OutOfMemory, e))?;
        buffer.resize(capacity, 0);
        Ok(Self {
            reader,
            writer,
            buffer,
            start: 0,
            end: 0,
            eof: false,
            counts: Counts { read: 0, accepted: 0 },
        })
    }

    pub fn counts(&self) -> Counts {
        self.counts
    }
    pub fn pending(&self) -> &[u8] {
        &self.buffer[self.start..self.end]
    }
    pub fn eof(&self) -> bool {
        self.eof && self.start == self.end
    }

    /// Backpressure: the next read is impossible until the previous chunk is
    /// wholly accepted. A zero-byte read means EOF, not a successful write.
    pub fn read_chunk(&mut self, cancelled: &AtomicBool) -> io::Result<usize> {
        check_cancel(cancelled)?;
        if self.start != self.end {
            return Err(io::Error::new(
                io::ErrorKind::WouldBlock,
                "drain pending bytes before reading",
            ));
        }
        if self.eof {
            return Ok(0);
        }
        let remaining = u64::MAX - self.counts.read;
        if remaining == 0 {
            return Err(io::Error::other("stream read count exhausted"));
        }
        let available = self.buffer.len().min(usize::try_from(remaining).unwrap_or(usize::MAX));
        let count = self.reader.read(&mut self.buffer[..available])?;
        if count == 0 {
            self.eof = true;
        } else {
            self.counts.read += count as u64;
        }
        self.start = 0;
        self.end = count;
        Ok(count)
    }

    /// Returns exactly the count accepted by Write::write. Caller retains
    /// ownership of any remainder; a zero count is WriteZero, not completion.
    pub fn write_chunk(&mut self, cancelled: &AtomicBool) -> io::Result<usize> {
        check_cancel(cancelled)?;
        if self.start == self.end {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "no pending chunk"));
        }
        let remaining = u64::MAX - self.counts.accepted;
        if remaining == 0 {
            return Err(io::Error::other("stream accepted count exhausted"));
        }
        let end = self.start + (self.end - self.start).min(usize::try_from(remaining).unwrap_or(usize::MAX));
        let count = self.writer.write(&self.buffer[self.start..end])?;
        if count == 0 {
            return Err(io::Error::new(
                io::ErrorKind::WriteZero,
                "stream writer accepted no bytes",
            ));
        }
        self.counts.accepted += count as u64;
        self.start += count;
        Ok(count)
    }

    /// Only a drained EOF is eligible for completion. Flush may fail: its
    /// outcome is then unknown and must not be described as delivered.
    pub fn finish(mut self, cancelled: &AtomicBool) -> io::Result<Counts> {
        check_cancel(cancelled)?;
        if !self.eof() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "cannot finish before drained EOF",
            ));
        }
        self.writer.flush()?;
        Ok(self.counts)
    }

    /// Consumes the transfer and drops both I/O owners without flushing.
    pub fn cancel(self) -> Counts {
        self.counts
    }

    /// Transfers ownership of reader, writer and bounded buffer into this
    /// operation. On any error both owners are dropped; the error reports the
    /// accepted count, which may differ from durable delivery.
    pub fn run(self, cancelled: &AtomicBool) -> Result<Counts, TransferError> {
        self.run_with_check(|| check_cancel(cancelled))
    }

    /// Deterministic cancellation boundary for native stream scenarios.
    /// The limit counts bytes accepted by the writer, not bytes read.
    pub fn run_until(self, cancelled: &AtomicBool, accepted_limit: u64) -> Result<Counts, TransferError> {
        self.run_with_check_limit(|| check_cancel(cancelled), Some(accepted_limit))
    }

    /// Trusted runtime adapter hook; no callback is expressible by RAL source.
    /// The check runs before each I/O syscall, never during a blocked syscall.
    pub fn run_with_check(self, check: impl FnMut() -> io::Result<()>) -> Result<Counts, TransferError> {
        self.run_with_check_limit(check, None)
    }

    fn run_with_check_limit(
        mut self,
        mut check: impl FnMut() -> io::Result<()>,
        accepted_limit: Option<u64>,
    ) -> Result<Counts, TransferError> {
        static NOT_CANCELLED: AtomicBool = AtomicBool::new(false);
        loop {
            if accepted_limit.is_some_and(|limit| self.counts.accepted >= limit) {
                return Err(TransferError {
                    counts: self.counts,
                    error: io::Error::new(io::ErrorKind::Interrupted, "stream cancelled at accepted-byte limit"),
                });
            }
            if self.pending().is_empty() && !self.eof {
                if let Err(error) = check() {
                    return Err(TransferError {
                        counts: self.counts,
                        error,
                    });
                }
                if let Err(error) = self.read_chunk(&NOT_CANCELLED) {
                    return Err(TransferError {
                        counts: self.counts,
                        error,
                    });
                }
            }
            if let Err(error) = check() {
                return Err(TransferError {
                    counts: self.counts,
                    error,
                });
            }
            if self.eof() {
                let counts = self.counts;
                return self
                    .finish(&NOT_CANCELLED)
                    .map_err(|error| TransferError { counts, error });
            }
            if let Err(error) = self.write_limited(&NOT_CANCELLED, accepted_limit) {
                return Err(TransferError {
                    counts: self.counts,
                    error,
                });
            }
        }
    }

    fn write_limited(&mut self, cancelled: &AtomicBool, accepted_limit: Option<u64>) -> io::Result<usize> {
        if let Some(limit) = accepted_limit {
            check_cancel(cancelled)?;
            let remaining = limit.saturating_sub(self.counts.accepted);
            if remaining == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::Interrupted,
                    "stream cancelled at accepted-byte limit",
                ));
            }
            let end = self.start + (self.end - self.start).min(usize::try_from(remaining).unwrap_or(usize::MAX));
            let count = self.writer.write(&self.buffer[self.start..end])?;
            if count == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::WriteZero,
                    "stream writer accepted no bytes",
                ));
            }
            self.counts.accepted += count as u64;
            self.start += count;
            Ok(count)
        } else {
            self.write_chunk(cancelled)
        }
    }
}
/// The handle is the cancellation owner; reader, writer and buffer move into
/// the worker. Dropping the handle cancels and joins it; I/O adapters must
/// unblock or use finite timeouts to make cancellation latency finite.
pub struct TransferWorker {
    scope: RequestScope,
    thread: Option<std::thread::JoinHandle<(Result<Counts, TransferError>, bool)>>,
}

impl TransferWorker {
    pub fn cancel(&self) {
        self.scope.cancel();
    }

    /// Outer error means worker panic (outcome unknown); inner error preserves
    /// read/accepted byte counts and never claims completed delivery.
    pub fn join(self) -> io::Result<Result<Counts, TransferError>> {
        self.join_measured().map(|(result, _)| result)
    }

    /// Measures the address of the owned payload buffer before and after
    /// crossing the worker boundary. This is not a claim about kernel copies.
    pub fn join_measured(mut self) -> io::Result<(Result<Counts, TransferError>, bool)> {
        self.thread
            .take()
            .expect("worker joined at most once")
            .join()
            .map_err(|_| io::Error::other("stream worker panicked; accepted-byte outcome unknown"))
    }
}

impl Drop for TransferWorker {
    fn drop(&mut self) {
        self.scope.cancel();
        if let Some(thread) = self.thread.take() {
            let _ = thread.join(); // on panic the owned I/O handles still drop
        }
    }
}

impl<R: Read + Send + 'static, W: Write + Send + 'static> OwnedTransfer<R, W> {
    /// The caller must supply a separately transferred response/worker scope,
    /// never a child of a request whose drop should not cancel committed work.
    pub fn spawn_with_scope(self, scope: RequestScope, accepted_limit: Option<u64>) -> io::Result<TransferWorker> {
        scope
            .check()
            .map_err(|e| io::Error::new(io::ErrorKind::Interrupted, format!("{e:?}")))?;
        let child = scope.child(
            scope
                .remaining()
                .map_err(|e| io::Error::new(io::ErrorKind::Interrupted, format!("{e:?}")))?,
        );
        let owner_buffer_address = self.buffer.as_ptr() as usize;
        let thread = std::thread::Builder::new()
            .name("ral-stream-transfer".into())
            .spawn(move || {
                let same_address = self.buffer.as_ptr() as usize == owner_buffer_address;
                let outcome = self.run_with_check_limit(
                    || {
                        child
                            .check()
                            .map_err(|e| io::Error::new(io::ErrorKind::Interrupted, format!("{e:?}")))
                    },
                    accepted_limit,
                );
                (outcome, same_address)
            })?;
        Ok(TransferWorker {
            scope,
            thread: Some(thread),
        })
    }
}

/// Owned-chunk source for an HTTP Body adapter. The caller must move each
/// Vec into a bounded queue; `read` is the input count, NOT network delivery.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Produced {
    pub read: u64,
    pub chunks: u64,
}

pub struct OwnedChunks<R: Read> {
    reader: R,
    capacity: usize,
    eof: bool,
    produced: Produced,
}

impl<R: Read> OwnedChunks<R> {
    pub fn new(reader: R, capacity: usize) -> io::Result<Self> {
        if !(1..=65_536).contains(&capacity) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "chunk capacity must be 1..65536",
            ));
        }
        Ok(Self {
            reader,
            capacity,
            eof: false,
            produced: Produced { read: 0, chunks: 0 },
        })
    }

    pub fn counts(&self) -> Produced {
        self.produced
    }

    /// The scope check is supplied by trusted runtime code, not RAL source.
    /// It runs immediately before the blocking read, never during it. No
    /// payload buffer is copied: Read fills the Vec transferred to the sink.
    pub fn next_chunk(&mut self, mut check: impl FnMut() -> io::Result<()>) -> io::Result<Option<Vec<u8>>> {
        if self.eof {
            return Ok(None);
        }
        check()?;
        let remaining = u64::MAX - self.produced.read;
        if remaining == 0 || self.produced.chunks == u64::MAX {
            return Err(io::Error::other("chunk counters exhausted"));
        }
        let size = self.capacity.min(usize::try_from(remaining).unwrap_or(usize::MAX));
        let mut chunk = Vec::new();
        chunk
            .try_reserve_exact(size)
            .map_err(|e| io::Error::new(io::ErrorKind::OutOfMemory, e))?;
        chunk.resize(size, 0);
        let count = self.reader.read(&mut chunk)?;
        if count == 0 {
            self.eof = true;
            return Ok(None);
        }
        chunk.truncate(count);
        self.produced.read += count as u64;
        self.produced.chunks += 1;
        Ok(Some(chunk))
    }

    /// Completion of input only. The HTTP Body adapter must separately
    /// account for locally accepted frames and receiver disconnection.
    pub fn finish(self, mut check: impl FnMut() -> io::Result<()>) -> io::Result<Produced> {
        check()?;
        if !self.eof {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "input EOF not reached"));
        }
        Ok(self.produced)
    }

    pub fn cancel(self) -> Produced {
        self.produced
    }
}

#[derive(Debug)]
pub struct TransferError {
    pub counts: Counts,
    pub error: io::Error,
}

impl std::fmt::Display for TransferError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{} (read {}, accepted {}; completion not confirmed)",
            self.error, self.counts.read, self.counts.accepted
        )
    }
}

impl std::error::Error for TransferError {}

fn check_cancel(cancelled: &AtomicBool) -> io::Result<()> {
    if cancelled.load(Ordering::Acquire) {
        Err(io::Error::new(
            io::ErrorKind::Interrupted,
            "stream cancelled; delivery may be partial",
        ))
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    struct Partial(Vec<u8>);
    impl Write for Partial {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            let count = bytes.len().min(2);
            self.0.extend_from_slice(&bytes[..count]);
            Ok(count)
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn partial_writes_preserve_remainder_and_counts() {
        let cancelled = AtomicBool::new(false);
        let mut transfer = OwnedTransfer::new(Cursor::new(b"abcdef".to_vec()), Partial(Vec::new()), 3).unwrap();
        assert_eq!(transfer.read_chunk(&cancelled).unwrap(), 3);
        assert_eq!(transfer.write_chunk(&cancelled).unwrap(), 2);
        assert_eq!(transfer.pending(), b"c");
        assert_eq!(
            transfer.read_chunk(&cancelled).unwrap_err().kind(),
            io::ErrorKind::WouldBlock
        );
        assert_eq!(transfer.write_chunk(&cancelled).unwrap(), 1);
        assert_eq!(transfer.read_chunk(&cancelled).unwrap(), 3);
        assert_eq!(transfer.write_chunk(&cancelled).unwrap(), 2);
        assert_eq!(transfer.write_chunk(&cancelled).unwrap(), 1);
        assert_eq!(transfer.read_chunk(&cancelled).unwrap(), 0);
        assert_eq!(transfer.finish(&cancelled).unwrap(), Counts { read: 6, accepted: 6 });
    }

    #[test]
    fn cancelled_transfer_is_not_reported_complete() {
        let cancelled = AtomicBool::new(false);
        let mut transfer = OwnedTransfer::new(Cursor::new(b"abcd".to_vec()), Partial(Vec::new()), 4).unwrap();
        transfer.read_chunk(&cancelled).unwrap();
        transfer.write_chunk(&cancelled).unwrap();
        cancelled.store(true, Ordering::Release);
        assert_eq!(
            transfer.write_chunk(&cancelled).unwrap_err().kind(),
            io::ErrorKind::Interrupted
        );
        assert_eq!(transfer.cancel(), Counts { read: 4, accepted: 2 });
    }
    #[test]
    fn scoped_cancellation_reports_partial_count() {
        let mut checks = 0usize;
        let transfer = OwnedTransfer::new(Cursor::new(b"abcdef".to_vec()), Partial(Vec::new()), 6).unwrap();
        let error = transfer
            .run_with_check(|| {
                checks += 1;
                if checks >= 3 {
                    Err(io::Error::new(io::ErrorKind::Interrupted, "scope ended"))
                } else {
                    Ok(())
                }
            })
            .unwrap_err();
        assert_eq!(error.error.kind(), io::ErrorKind::Interrupted);
        assert_eq!(error.counts, Counts { read: 6, accepted: 2 });
    }

    #[test]
    fn cannot_finish_with_unaccepted_bytes() {
        let cancelled = AtomicBool::new(false);
        let mut transfer = OwnedTransfer::new(Cursor::new(b"abc".to_vec()), Partial(Vec::new()), 3).unwrap();
        transfer.read_chunk(&cancelled).unwrap();
        assert_eq!(
            transfer.finish(&cancelled).unwrap_err().kind(),
            io::ErrorKind::InvalidInput
        );
    }
    #[test]
    fn owned_chunks_enforce_capacity_and_eof() {
        let mut source = OwnedChunks::new(Cursor::new(b"abcde".to_vec()), 2).unwrap();
        assert_eq!(source.next_chunk(|| Ok(())).unwrap().as_deref(), Some(&b"ab"[..]));
        assert_eq!(source.next_chunk(|| Ok(())).unwrap().as_deref(), Some(&b"cd"[..]));
        assert_eq!(source.next_chunk(|| Ok(())).unwrap().as_deref(), Some(&b"e"[..]));
        assert!(source.next_chunk(|| Ok(())).unwrap().is_none());
        assert_eq!(source.finish(|| Ok(())).unwrap(), Produced { read: 5, chunks: 3 });
    }

    #[test]
    fn owned_chunks_stop_before_next_read_when_scope_cancelled() {
        let mut source = OwnedChunks::new(Cursor::new(b"abcdef".to_vec()), 2).unwrap();
        assert_eq!(source.next_chunk(|| Ok(())).unwrap().unwrap().as_slice(), b"ab");
        let error = source
            .next_chunk(|| Err(io::Error::new(io::ErrorKind::Interrupted, "scope ended")))
            .unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::Interrupted);
        assert_eq!(source.cancel(), Produced { read: 2, chunks: 1 });
    }
    #[test]
    fn worker_cancellation_releases_owned_reader_once() {
        use std::sync::{atomic::AtomicUsize, Arc};
        struct Reader {
            drops: Arc<AtomicUsize>,
        }
        impl Read for Reader {
            fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
                out[0] = b'x';
                Ok(1)
            }
        }
        impl Drop for Reader {
            fn drop(&mut self) {
                self.drops.fetch_add(1, Ordering::SeqCst);
            }
        }
        let drops = Arc::new(AtomicUsize::new(0));
        let mut producer = OwnedChunks::new(
            Reader {
                drops: Arc::clone(&drops),
            },
            4,
        )
        .unwrap();
        assert_eq!(producer.next_chunk(|| Ok(())).unwrap().unwrap(), b"x");
        assert_eq!(producer.cancel(), Produced { read: 1, chunks: 1 });
        assert_eq!(drops.load(Ordering::SeqCst), 1);
    }
    #[test]
    fn owned_chunk_reuses_read_buffer_at_handoff() {
        use std::sync::{atomic::AtomicUsize, Arc};
        struct Observe {
            write_pointer: Arc<AtomicUsize>,
        }
        impl Read for Observe {
            fn read(&mut self, output: &mut [u8]) -> io::Result<usize> {
                self.write_pointer.store(output.as_mut_ptr() as usize, Ordering::SeqCst);
                output[..3].copy_from_slice(b"abc");
                Ok(3)
            }
        }
        let observed = Arc::new(AtomicUsize::new(0));
        let mut producer = OwnedChunks::new(
            Observe {
                write_pointer: Arc::clone(&observed),
            },
            4,
        )
        .unwrap();
        let chunk = producer.next_chunk(|| Ok(())).unwrap().unwrap();
        assert_eq!(chunk.as_slice(), b"abc");
        assert_eq!(chunk.as_ptr() as usize, observed.load(Ordering::SeqCst));
        producer.cancel();
    }
}
