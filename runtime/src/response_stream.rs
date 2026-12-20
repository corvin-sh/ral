use crate::scope::RequestScope;
use futures_util::stream;
use http_body_util::StreamBody;
use hyper::body::{Body, Bytes, Frame};
use std::io;
use std::time::Duration;
use tokio::sync::mpsc;

/// Caller creates a bounded `mpsc::channel::<Vec<u8>>(2)` and moves each
/// produced chunk into it. `Bytes::from(Vec)` takes ownership, not a copy.
/// The HTTP response owns `scope` after `transfer_to_response`, so dropping
/// this body on disconnect cancels its producer's inherited child scope.
pub fn owned_frames(
    receiver: mpsc::Receiver<Vec<u8>>,
    scope: RequestScope,
) -> impl Body<Data = Bytes, Error = io::Error> + Send + 'static {
    let frames = stream::unfold((receiver, scope, false), |(mut receiver, scope, ended)| async move {
        if ended {
            return None;
        }
        loop {
            if let Err(error) = scope.check() {
                return Some((
                    Err(io::Error::new(
                        io::ErrorKind::TimedOut,
                        format!("response scope: {error:?}"),
                    )),
                    (receiver, scope, true),
                ));
            }
            tokio::select! {
                data = receiver.recv() => {
                    return data.map(|data| (Ok(Frame::data(Bytes::from(data))), (receiver, scope, false)));
                }
                _ = tokio::time::sleep(Duration::from_millis(25)) => {}
            }
        }
    });
    StreamBody::new(frames)
}

#[cfg(test)]
mod tests {
    use super::*;
    use http_body_util::BodyExt;

    #[tokio::test]
    async fn bounded_frames_take_chunk_ownership_and_cancel_on_disconnect() {
        let incoming = RequestScope::new(Duration::from_secs(2), "stream".into());
        let response_owner = incoming.transfer_to_response().unwrap();
        let producer = response_owner.child(Duration::from_secs(2));
        let (sender, receiver) = mpsc::channel(2);
        let chunk = vec![b'a'; 65_536];
        let original_pointer = chunk.as_ptr();
        sender.try_send(chunk).unwrap();
        sender.try_send(vec![b'b'; 65_536]).unwrap();
        assert!(matches!(
            sender.try_send(vec![b'c']),
            Err(mpsc::error::TrySendError::Full(_))
        ));
        // The two queued buffers total 131072 payload bytes. A third is not
        // admitted; this is not a measurement of TLS/kernel/hyper buffering.
        let mut body = Box::pin(owned_frames(receiver, response_owner));
        let frame = body.frame().await.unwrap().unwrap().into_data().unwrap();
        assert_eq!(frame.len(), 65_536);
        assert_eq!(
            frame.as_ptr(),
            original_pointer,
            "Vec->Bytes ownership handoff copied payload"
        );
        drop(frame);
        drop(sender);
        drop(body);
        assert_eq!(producer.check(), Err(crate::scope::ScopeError::Cancelled));
    }
}
