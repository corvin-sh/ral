use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScopeError {
    Cancelled,
    DeadlineExceeded,
}

#[derive(Debug)]
struct Cancellation {
    cancelled: AtomicBool,
    parent: Option<Arc<Cancellation>>,
}

/// Child operations inherit parent cancellation and an equal or earlier
/// monotonic deadline. Explicit transfer moves ownership into another adapter
/// whose scope is independently cancelled on drop but never extends deadline.
#[derive(Debug)]
pub struct RequestScope {
    deadline: Instant,
    cancellation: Arc<Cancellation>,
    correlation: String,
}

impl RequestScope {
    pub fn new(timeout: Duration, correlation: String) -> Self {
        Self::with_deadline(
            Instant::now().checked_add(timeout).unwrap_or_else(Instant::now),
            correlation,
        )
    }

    pub fn with_deadline(deadline: Instant, correlation: String) -> Self {
        Self {
            deadline,
            cancellation: Arc::new(Cancellation {
                cancelled: AtomicBool::new(false),
                parent: None,
            }),
            correlation,
        }
    }

    pub fn deadline(&self) -> Instant {
        self.deadline
    }

    pub fn child(&self, timeout: Duration) -> Self {
        Self {
            deadline: self
                .deadline
                .min(Instant::now().checked_add(timeout).unwrap_or(self.deadline)),
            cancellation: Arc::new(Cancellation {
                cancelled: AtomicBool::new(false),
                parent: Some(Arc::clone(&self.cancellation)),
            }),
            correlation: self.correlation.clone(),
        }
    }

    /// Trusted owning adapters only: transfer a post-commit response body or
    /// moved worker handles to a distinct owner without extending the absolute
    /// deadline. The returned scope is cancelled when that owner drops.
    pub fn transfer_to_response(&self) -> Result<Self, ScopeError> {
        self.check()?;
        Ok(Self::with_deadline(self.deadline, self.correlation.clone()))
    }

    pub fn correlation(&self) -> &str {
        &self.correlation
    }

    pub fn cancel(&self) {
        self.cancellation.cancelled.store(true, Ordering::Release);
    }

    pub fn check(&self) -> Result<(), ScopeError> {
        let mut node = Some(&self.cancellation);
        while let Some(current) = node {
            if current.cancelled.load(Ordering::Acquire) {
                return Err(ScopeError::Cancelled);
            }
            node = current.parent.as_ref();
        }
        if Instant::now() >= self.deadline {
            return Err(ScopeError::DeadlineExceeded);
        }
        Ok(())
    }

    pub fn remaining(&self) -> Result<Duration, ScopeError> {
        self.check()?;
        let remaining = self.deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            return Err(ScopeError::DeadlineExceeded);
        }
        Ok(remaining)
    }
}

impl Drop for RequestScope {
    fn drop(&mut self) {
        self.cancel();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn child_does_not_extend_deadline_or_outlive_parent() {
        let parent = RequestScope::new(Duration::from_secs(20), "abc".into());
        let child = parent.child(Duration::from_secs(30));
        assert!(child.remaining().unwrap() <= Duration::from_secs(20));
        drop(parent);
        assert_eq!(child.check(), Err(ScopeError::Cancelled));
    }

    #[test]
    fn cancellation_and_expiry_propagate() {
        let parent = RequestScope::new(Duration::from_secs(20), "abc".into());
        let child = parent.child(Duration::from_secs(10));
        parent.cancel();
        assert_eq!(child.check(), Err(ScopeError::Cancelled));
        let expired = RequestScope::new(Duration::ZERO, "expired".into());
        assert_eq!(expired.check(), Err(ScopeError::DeadlineExceeded));
    }
    #[test]
    fn explicitly_transferred_response_preserves_deadline_not_parent_cancellation() {
        let parent = RequestScope::new(Duration::from_secs(10), "response-owner".into());
        let response = parent.transfer_to_response().unwrap();
        assert_eq!(response.deadline(), parent.deadline());
        assert_eq!(response.correlation(), parent.correlation());
        drop(parent);
        assert_eq!(response.check(), Ok(()));
        response.cancel();
        assert_eq!(response.check(), Err(ScopeError::Cancelled));
    }
}
