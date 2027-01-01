// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2023-2026 The s3s Authors

use crate::error::*;

use s3s::StdError;

use numeric_cast::NumericCast;
use tokio::io::AsyncReadExt;
use tokio::io::AsyncWrite;
use tokio::io::AsyncWriteExt;
use tokio_util::io::ReaderStream;

use bytes::Bytes;
use futures::pin_mut;
use futures::{Stream, StreamExt};
use transform_stream::AsyncTryStream;

pub async fn copy_bytes<S, W>(mut stream: S, writer: &mut W) -> Result<u64>
where
    S: Stream<Item = Result<Bytes, StdError>> + Unpin,
    W: AsyncWrite + Unpin,
{
    let mut nwritten: u64 = 0;
    while let Some(result) = stream.next().await {
        let bytes = match result {
            Ok(x) => x,
            Err(e) => return Err(Error::new(e)),
        };
        writer.write_all(&bytes).await?;
        nwritten += bytes.len() as u64;
    }
    writer.flush().await?;
    Ok(nwritten)
}

pub fn bytes_stream<S, E>(stream: S, content_length: usize) -> impl Stream<Item = Result<Bytes, E>> + Send + 'static
where
    S: Stream<Item = Result<Bytes, E>> + Send + 'static,
    E: Send + 'static,
{
    AsyncTryStream::<Bytes, E, _>::new(|mut y| async move {
        pin_mut!(stream);
        let mut remaining: usize = content_length;
        while let Some(result) = stream.next().await {
            let mut bytes = result?;
            if bytes.len() > remaining {
                bytes.truncate(remaining);
            }
            remaining -= bytes.len();
            y.yield_ok(bytes).await;
        }
        Ok(())
    })
}

/// How much of a file one trip to the blocking pool reads.
const FILE_CHUNK_BYTES: usize = 256 * 1024;

/// Keeps the kernel from reading past the end of a range. A range read looks sequential, so
/// readahead fetches data after it that no one asked for.
#[cfg(target_os = "linux")]
fn disable_readahead(file: &tokio::fs::File) {
    if let Err(err) = rustix::fs::fadvise(file, 0, None, rustix::fs::Advice::Random) {
        tracing::debug!("could not disable readahead: {err}");
    }
}

#[cfg(not(target_os = "linux"))]
fn disable_readahead(_: &tokio::fs::File) {}

/// Streams the next `content_length` bytes of `file` and reads nothing past them.
pub fn file_stream(file: tokio::fs::File, content_length: usize) -> impl Stream<Item = std::io::Result<Bytes>> + Send + 'static {
    disable_readahead(&file);
    let chunk = content_length.clamp(1, FILE_CHUNK_BYTES);
    let file = file.take(content_length.numeric_cast::<u64>());
    bytes_stream(ReaderStream::with_capacity(file, chunk), content_length)
}

pub fn hex(input: impl AsRef<[u8]>) -> String {
    hex_simd::encode_to_string(input.as_ref(), hex_simd::AsciiCase::Lower)
}
