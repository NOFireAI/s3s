// SPDX-License-Identifier: Apache-2.0
// SPDX-FileCopyrightText: 2023-2026 The s3s Authors

use crate::fs::FileSystem;
use crate::fs::InternalInfo;
use crate::fs::remove_file_if_exists;
use crate::utils::*;

use s3s::S3;
use s3s::S3Result;
use s3s::crypto::Checksum;
use s3s::crypto::Md5;
use s3s::dto::*;
use s3s::s3_error;
use s3s::{S3Request, S3Response};

use std::fmt::Write as _;
use std::fs::FileTimes;
use std::io;
use std::ops::Neg;
use std::ops::Not;
use std::path::Component;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

use tokio::fs;
use tokio::io::AsyncReadExt;
use tokio::io::AsyncSeekExt;
use tokio::io::AsyncWriteExt;

use futures::TryStreamExt;
use numeric_cast::NumericCast;
use stdx::default::default;
use tracing::{debug, warn};
use uuid::Uuid;

/// Maps a path that no longer exists to `None`, leaving every other error intact.
///
/// A listing walks the tree entry by entry, so an object deleted while the walk runs can be gone
/// by the time the walk reaches it. S3 omits such an object from the listing instead of failing
/// the request.
///
/// The walkers keep the bucket root out of this treatment: a bucket that no longer exists is
/// reported as `NoSuchBucket`, not as an empty listing.
fn skip_vanished<T>(result: io::Result<T>) -> io::Result<Option<T>> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(err) => Err(err),
    }
}

fn normalize_path(path: &Path, delimiter: &str) -> Option<String> {
    let mut normalized = String::new();
    let mut first = true;
    for component in path.components() {
        match component {
            Component::RootDir | Component::CurDir | Component::ParentDir | Component::Prefix(_) => {
                return None;
            }
            Component::Normal(name) => {
                let name = name.to_str()?;
                if !first {
                    normalized.push_str(delimiter);
                }
                normalized.push_str(name);
                first = false;
            }
        }
    }
    Some(normalized)
}

/// <https://developer.mozilla.org/en-US/docs/Web/HTTP/Headers/Content-Range>
fn fmt_content_range(start: u64, end_inclusive: u64, size: u64) -> String {
    format!("bytes {start}-{end_inclusive}/{size}")
}

fn enable_expected_checksums(hasher: &mut s3s::checksum::ChecksumHasher, checksum: &s3s::dto::Checksum) {
    if checksum.checksum_crc32.is_some() {
        hasher.crc32 = Some(default());
    }
    if checksum.checksum_crc32c.is_some() {
        hasher.crc32c = Some(default());
    }
    if checksum.checksum_sha1.is_some() {
        hasher.sha1 = Some(default());
    }
    if checksum.checksum_sha256.is_some() {
        hasher.sha256 = Some(default());
    }
    if checksum.checksum_crc64nvme.is_some() {
        hasher.crc64nvme = Some(default());
    }
    if checksum.checksum_sha512.is_some() {
        hasher.sha512 = Some(default());
    }
    if checksum.checksum_md5.is_some() {
        hasher.md5 = Some(default());
    }
    if checksum.checksum_xxhash64.is_some() {
        hasher.xxhash64 = Some(default());
    }
    if checksum.checksum_xxhash3.is_some() {
        hasher.xxhash3 = Some(default());
    }
    if checksum.checksum_xxhash128.is_some() {
        hasher.xxhash128 = Some(default());
    }
}

fn enable_checksum_algorithm(hasher: &mut s3s::checksum::ChecksumHasher, algorithm: &str) -> S3Result<()> {
    match algorithm {
        ChecksumAlgorithm::CRC32 => hasher.crc32 = Some(default()),
        ChecksumAlgorithm::CRC32C => hasher.crc32c = Some(default()),
        ChecksumAlgorithm::SHA1 => hasher.sha1 = Some(default()),
        ChecksumAlgorithm::SHA256 => hasher.sha256 = Some(default()),
        ChecksumAlgorithm::CRC64NVME => hasher.crc64nvme = Some(default()),
        ChecksumAlgorithm::SHA512 => hasher.sha512 = Some(default()),
        ChecksumAlgorithm::MD5 => hasher.md5 = Some(default()),
        ChecksumAlgorithm::XXHASH64 => hasher.xxhash64 = Some(default()),
        ChecksumAlgorithm::XXHASH3 => hasher.xxhash3 = Some(default()),
        ChecksumAlgorithm::XXHASH128 => hasher.xxhash128 = Some(default()),
        _ => return Err(s3_error!(NotImplemented, "Unsupported checksum algorithm")),
    }
    Ok(())
}

fn checksum_mismatch(actual: &s3s::dto::Checksum, expected: &s3s::dto::Checksum) -> Option<&'static str> {
    if expected.checksum_crc32.is_some() && actual.checksum_crc32 != expected.checksum_crc32 {
        return Some("checksum_crc32");
    }
    if expected.checksum_crc32c.is_some() && actual.checksum_crc32c != expected.checksum_crc32c {
        return Some("checksum_crc32c");
    }
    if expected.checksum_sha1.is_some() && actual.checksum_sha1 != expected.checksum_sha1 {
        return Some("checksum_sha1");
    }
    if expected.checksum_sha256.is_some() && actual.checksum_sha256 != expected.checksum_sha256 {
        return Some("checksum_sha256");
    }
    if expected.checksum_crc64nvme.is_some() && actual.checksum_crc64nvme != expected.checksum_crc64nvme {
        return Some("checksum_crc64nvme");
    }
    if expected.checksum_sha512.is_some() && actual.checksum_sha512 != expected.checksum_sha512 {
        return Some("checksum_sha512");
    }
    if expected.checksum_md5.is_some() && actual.checksum_md5 != expected.checksum_md5 {
        return Some("checksum_md5");
    }
    if expected.checksum_xxhash64.is_some() && actual.checksum_xxhash64 != expected.checksum_xxhash64 {
        return Some("checksum_xxhash64");
    }
    if expected.checksum_xxhash3.is_some() && actual.checksum_xxhash3 != expected.checksum_xxhash3 {
        return Some("checksum_xxhash3");
    }
    if expected.checksum_xxhash128.is_some() && actual.checksum_xxhash128 != expected.checksum_xxhash128 {
        return Some("checksum_xxhash128");
    }
    None
}

fn has_any_checksum(checksum: &s3s::dto::Checksum) -> bool {
    checksum.checksum_crc32.is_some()
        || checksum.checksum_crc32c.is_some()
        || checksum.checksum_sha1.is_some()
        || checksum.checksum_sha256.is_some()
        || checksum.checksum_crc64nvme.is_some()
        || checksum.checksum_sha512.is_some()
        || checksum.checksum_md5.is_some()
        || checksum.checksum_xxhash64.is_some()
        || checksum.checksum_xxhash3.is_some()
        || checksum.checksum_xxhash128.is_some()
}

fn completed_part_checksum(part: &CompletedPart) -> s3s::dto::Checksum {
    s3s::dto::Checksum {
        checksum_crc32: part.checksum_crc32.clone(),
        checksum_crc32c: part.checksum_crc32c.clone(),
        checksum_sha1: part.checksum_sha1.clone(),
        checksum_sha256: part.checksum_sha256.clone(),
        checksum_crc64nvme: part.checksum_crc64nvme.clone(),
        checksum_sha512: part.checksum_sha512.clone(),
        checksum_md5: part.checksum_md5.clone(),
        checksum_xxhash64: part.checksum_xxhash64.clone(),
        checksum_xxhash3: part.checksum_xxhash3.clone(),
        checksum_xxhash128: part.checksum_xxhash128.clone(),
        ..Default::default()
    }
}

impl FileSystem {
    /// Checks a write's `If-None-Match: *` and `If-Match` conditions against the stored object.
    /// A write calls this once as an early refusal and again under the object's write lock, where
    /// the answer cannot change before the write publishes.
    async fn check_write_conditions(
        &self,
        bucket: &str,
        key: &str,
        object_path: &Path,
        if_none_match: Option<&ETagCondition>,
        if_match: Option<&ETagCondition>,
    ) -> S3Result<()> {
        if let Some(condition) = if_none_match
            && condition.is_any()
            && object_path.exists()
        {
            return Err(s3_error!(PreconditionFailed, "Object already exists"));
        }
        if let Some(condition) = if_match {
            if !object_path.exists() {
                return Err(s3_error!(PreconditionFailed, "Object does not exist"));
            }
            if let Some(expected) = condition.as_etag() {
                let info = self.load_internal_info(bucket, key).await?;
                let etag_value = match info.as_ref().and_then(crate::checksum::load_e_tag) {
                    Some(v) => v,
                    None => self.get_md5_sum(bucket, key).await?,
                };
                if !ETag::Strong(etag_value).strong_cmp(expected) {
                    return Err(s3_error!(PreconditionFailed, "ETag does not match"));
                }
            }
        }
        Ok(())
    }
}

#[async_trait::async_trait]
impl S3 for FileSystem {
    #[tracing::instrument]
    async fn create_bucket(&self, req: S3Request<CreateBucketInput>) -> S3Result<S3Response<CreateBucketOutput>> {
        let input = req.input;
        let path = self.get_bucket_path(&input.bucket)?;

        if path.exists() {
            return Err(s3_error!(BucketAlreadyExists));
        }

        try_!(fs::create_dir(&path).await);

        let output = CreateBucketOutput::default(); // TODO: handle other fields
        Ok(S3Response::new(output))
    }

    #[tracing::instrument]
    async fn copy_object(&self, req: S3Request<CopyObjectInput>) -> S3Result<S3Response<CopyObjectOutput>> {
        let input = req.input;
        let (bucket, key) = match input.copy_source {
            CopySource::AccessPoint { .. } | CopySource::Outpost { .. } => return Err(s3_error!(NotImplemented)),
            CopySource::Bucket { ref bucket, ref key, .. } => (bucket, key),
        };

        let src_path = self.get_object_path(bucket, key)?;
        let dst_path = self.get_object_path(&input.bucket, &input.key)?;

        let object_guards = self.lock_object_copy(bucket, key, &input.bucket, &input.key).await;
        if src_path.exists().not() {
            return Err(s3_error!(NoSuchKey));
        }

        if self.get_bucket_path(&input.bucket)?.exists().not() {
            return Err(s3_error!(NoSuchBucket));
        }

        let file_metadata = try_!(fs::metadata(&src_path).await);
        let src_last_modified = Timestamp::from(try_!(file_metadata.modified()));

        // Always load internal info – needed for ETag derivation and checksum propagation.
        let src_info = self.load_internal_info(bucket, key).await?;

        // Derive source ETag from stored internal info when available.
        // For ETag-based conditions, fall back to MD5 only when no stored ETag exists.
        let mut src_etag: Option<ETag> = src_info.as_ref().and_then(crate::checksum::load_e_tag).map(ETag::Strong);

        // S3 precedence: If-Match overrides If-Unmodified-Since.
        if let Some(ref condition) = input.copy_source_if_match {
            if src_etag.is_none() {
                src_etag = Some(ETag::Strong(self.get_md5_sum(bucket, key).await?));
            }
            let src = src_etag.as_ref().ok_or_else(|| s3_error!(InternalError))?;
            let matches = match condition {
                ETagCondition::Any => true,
                ETagCondition::ETag(etag) => src.strong_cmp(etag),
            };
            if !matches {
                return Err(s3_error!(PreconditionFailed));
            }
        } else if let Some(ref if_unmodified_since) = input.copy_source_if_unmodified_since
            && src_last_modified > *if_unmodified_since
        {
            return Err(s3_error!(PreconditionFailed));
        }

        // S3 precedence: If-None-Match overrides If-Modified-Since.
        if let Some(ref condition) = input.copy_source_if_none_match {
            if src_etag.is_none() {
                src_etag = Some(ETag::Strong(self.get_md5_sum(bucket, key).await?));
            }
            let src = src_etag.as_ref().ok_or_else(|| s3_error!(InternalError))?;
            let matches = match condition {
                ETagCondition::Any => true,
                ETagCondition::ETag(etag) => src.weak_cmp(etag),
            };
            if matches {
                return Err(s3_error!(PreconditionFailed));
            }
        } else if let Some(ref if_modified_since) = input.copy_source_if_modified_since
            && src_last_modified <= *if_modified_since
        {
            return Err(s3_error!(PreconditionFailed));
        }

        // Derive the destination ETag from the source ETag when available.
        // This preserves non-MD5 ETag formats (e.g., multipart `{hash}-{part_count}`)
        // and avoids re-hashing the copied bytes when the source has a stored ETag.
        let dst_etag_str = match src_etag {
            Some(etag) => etag.into_value(),
            None => self.get_md5_sum(bucket, key).await?,
        };

        // The destination's files are staged and renamed into place, never rewritten in place, so
        // a reader still streaming the old body keeps reading the old bytes. A self-replace leaves
        // the body untouched and only updates LastModified.
        let mut staged = Vec::new();
        let in_place_last_modified = if src_path == dst_path {
            let now = SystemTime::now();
            let file = try_!(std::fs::OpenOptions::new().write(true).open(&dst_path));
            try_!(file.set_times(FileTimes::new().set_modified(now)));
            debug!(path = %dst_path.display(), "replace file in place");
            Some(Timestamp::from(now))
        } else {
            let mut src_file = try_!(fs::File::open(&src_path).await);
            let mut file_writer = self.prepare_file_write(&dst_path).await?;
            let _ = try_!(tokio::io::copy(&mut src_file, file_writer.writer()).await);
            staged.push(file_writer.stage().await?);
            debug!(from = %src_path.display(), to = %dst_path.display(), "copy file");
            None
        };

        // `MetadataDirective` defaults to `COPY` per AWS API: when the
        // header is absent the destination should inherit the source's
        // metadata sidecar verbatim. When set to `REPLACE`, the
        // destination's metadata is built fresh from the request and
        // anything from the source is dropped (matching the behaviour
        // documented at
        // https://docs.aws.amazon.com/AmazonS3/latest/API/API_CopyObject.html).
        let replace_metadata = input
            .metadata_directive
            .as_ref()
            .is_some_and(|d| d.as_str() == MetadataDirective::REPLACE);

        if replace_metadata {
            let mut dst_attrs = crate::fs::ObjectAttributes {
                user_metadata: input.metadata,
                content_encoding: input.content_encoding,
                content_type: input.content_type,
                content_disposition: input.content_disposition,
                content_language: input.content_language,
                cache_control: input.cache_control,
                expires: None,
                website_redirect_location: input.website_redirect_location,
                checksum_algorithm: None,
                checksum_type: None,
            };
            dst_attrs.expires = input.expires;
            staged.push(self.stage_object_attributes(&input.bucket, &input.key, &dst_attrs).await?);
        } else {
            let src_metadata_path = self.get_metadata_path(bucket, key, None)?;
            if src_metadata_path.exists() {
                let dst_metadata_path = self.get_metadata_path(&input.bucket, &input.key, None)?;
                // A self-replace keeps the sidecar it already has.
                if src_metadata_path != dst_metadata_path {
                    let content = try_!(fs::read(&src_metadata_path).await);
                    staged.push(self.stage_bytes(&dst_metadata_path, &content).await?);
                }
            }
        }

        {
            let mut info = src_info.unwrap_or_default();
            crate::checksum::save_e_tag(&mut info, &dst_etag_str);
            staged.push(self.stage_internal_info(&input.bucket, &input.key, &info).await?);
        }
        crate::fs::publish(object_guards, staged).await?;

        let dst_last_modified = match in_place_last_modified {
            Some(last_modified) => last_modified,
            None => Timestamp::from(try_!(try_!(fs::metadata(&dst_path).await).modified())),
        };

        let copy_object_result = CopyObjectResult {
            e_tag: Some(ETag::Strong(dst_etag_str)),
            last_modified: Some(dst_last_modified),
            ..Default::default()
        };

        let output = CopyObjectOutput {
            copy_object_result: Some(copy_object_result),
            ..Default::default()
        };
        Ok(S3Response::new(output))
    }

    #[tracing::instrument]
    async fn delete_bucket(&self, req: S3Request<DeleteBucketInput>) -> S3Result<S3Response<DeleteBucketOutput>> {
        let input = req.input;
        let path = self.get_bucket_path(&input.bucket)?;
        if path.exists() {
            try_!(fs::remove_dir_all(path).await);
        } else {
            return Err(s3_error!(NoSuchBucket));
        }
        Ok(S3Response::new(DeleteBucketOutput {}))
    }

    #[tracing::instrument]
    async fn delete_object(&self, req: S3Request<DeleteObjectInput>) -> S3Result<S3Response<DeleteObjectOutput>> {
        let input = req.input;
        let path = self.get_object_path(&input.bucket, &input.key)?;
        let _object_guard = self.lock_object_write(&input.bucket, &input.key).await;
        if path.exists().not() {
            if self.get_bucket_path(&input.bucket)?.exists().not() {
                return Err(s3_error!(NoSuchBucket));
            }
            let output = DeleteObjectOutput::default();
            return Ok(S3Response::new(output));
        }
        if input.key.ends_with('/') {
            let mut dir = try_!(fs::read_dir(&path).await);
            let is_empty = try_!(dir.next_entry().await).is_none();
            if is_empty {
                try_!(fs::remove_dir(&path).await);
            }
        } else {
            try_!(fs::remove_file(&path).await);
        }
        let output = DeleteObjectOutput::default(); // TODO: handle other fields
        Ok(S3Response::new(output))
    }

    #[tracing::instrument]
    async fn delete_objects(&self, req: S3Request<DeleteObjectsInput>) -> S3Result<S3Response<DeleteObjectsOutput>> {
        let input = req.input;

        let mut deleted_objects: Vec<DeletedObject> = Vec::new();
        for object in input.delete.objects {
            let path = self.get_object_path(&input.bucket, &object.key)?;
            let object_guard = self.lock_object_write(&input.bucket, &object.key).await;
            if object.key.ends_with('/') {
                match fs::read_dir(&path).await {
                    Ok(mut dir) => {
                        let is_empty = try_!(dir.next_entry().await).is_none();
                        if is_empty {
                            try_!(fs::remove_dir(&path).await);
                        }
                    }
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(e) => {
                        let _: () = try_!(Err(e));
                    }
                }
            } else {
                match fs::remove_file(&path).await {
                    Ok(()) => {}
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(e) => {
                        let _: () = try_!(Err(e));
                    }
                }
            }
            drop(object_guard);

            let deleted_object = DeletedObject {
                key: Some(object.key),
                version_id: object.version_id,
                ..Default::default()
            };

            deleted_objects.push(deleted_object);
        }

        let output = DeleteObjectsOutput {
            deleted: Some(deleted_objects),
            ..Default::default()
        };
        Ok(S3Response::new(output))
    }

    #[tracing::instrument]
    async fn get_bucket_location(&self, req: S3Request<GetBucketLocationInput>) -> S3Result<S3Response<GetBucketLocationOutput>> {
        let input = req.input;
        let path = self.get_bucket_path(&input.bucket)?;

        if !path.exists() {
            return Err(s3_error!(NoSuchBucket));
        }

        let output = GetBucketLocationOutput::default();
        Ok(S3Response::new(output))
    }

    #[tracing::instrument]
    async fn get_object(&self, req: S3Request<GetObjectInput>) -> S3Result<S3Response<GetObjectOutput>> {
        let input = req.input;
        let object_path = self.get_object_path(&input.bucket, &input.key)?;

        // The body streams from the file opened here after the lock is released, so it stays the
        // version that the sidecars loaded under the same lock describe.
        let object_guard = self.lock_object_read(&input.bucket, &input.key).await;
        let mut file = fs::File::open(&object_path).await.map_err(|e| s3_error!(e, NoSuchKey))?;

        let file_metadata = try_!(file.metadata().await);
        let last_modified = Timestamp::from(try_!(file_metadata.modified()));
        let file_len = file_metadata.len();

        let (content_length, content_range) = match input.range {
            None => (file_len, None),
            Some(range) => {
                let file_range = range.check(file_len)?;
                let content_length = file_range.end - file_range.start;
                let content_range = fmt_content_range(file_range.start, file_range.end - 1, file_len);
                (content_length, Some(content_range))
            }
        };
        let content_length_usize = try_!(usize::try_from(content_length));
        let content_length_i64 = try_!(i64::try_from(content_length));

        match input.range {
            Some(Range::Int { first, .. }) => {
                try_!(file.seek(io::SeekFrom::Start(first)).await);
            }
            Some(Range::Suffix { length }) => {
                let neg_offset = length.numeric_cast::<i64>().neg();
                try_!(file.seek(io::SeekFrom::End(neg_offset)).await);
            }
            None => {}
        }

        let body = file_stream(file, content_length_usize);

        let obj_attrs = self.load_object_attributes(&input.bucket, &input.key, None).await?;

        let info = self.load_internal_info(&input.bucket, &input.key).await?;

        let md5_sum = match info.as_ref().and_then(crate::checksum::load_e_tag) {
            Some(e_tag) => e_tag,
            None => self.get_md5_sum(&input.bucket, &input.key).await?,
        };

        let checksum = match &info {
            // S3 skips returning the checksum if a range is specified that is
            // less than the whole file
            Some(info) if content_length == file_len => crate::checksum::from_internal_info(info),
            _ => default(),
        };
        drop(object_guard);

        #[allow(clippy::redundant_closure_for_method_calls)]
        let output = GetObjectOutput {
            body: Some(StreamingBlob::wrap(body)),
            content_length: Some(content_length_i64),
            content_range,
            last_modified: Some(last_modified),
            metadata: obj_attrs.as_ref().and_then(|a| a.user_metadata.clone()),
            content_encoding: obj_attrs.as_ref().and_then(|a| a.content_encoding.clone()),
            content_type: obj_attrs.as_ref().and_then(|a| a.content_type.clone()),
            content_disposition: obj_attrs.as_ref().and_then(|a| a.content_disposition.clone()),
            content_language: obj_attrs.as_ref().and_then(|a| a.content_language.clone()),
            cache_control: obj_attrs.as_ref().and_then(|a| a.cache_control.clone()),
            expires: obj_attrs.as_ref().and_then(|a| a.expires.clone()),
            website_redirect_location: obj_attrs.as_ref().and_then(|a| a.website_redirect_location.clone()),
            e_tag: Some(ETag::Strong(md5_sum)),
            checksum_crc32: checksum.checksum_crc32,
            checksum_crc32c: checksum.checksum_crc32c,
            checksum_sha1: checksum.checksum_sha1,
            checksum_sha256: checksum.checksum_sha256,
            checksum_crc64nvme: checksum.checksum_crc64nvme,
            checksum_sha512: checksum.checksum_sha512,
            checksum_md5: checksum.checksum_md5,
            checksum_xxhash64: checksum.checksum_xxhash64,
            checksum_xxhash3: checksum.checksum_xxhash3,
            checksum_xxhash128: checksum.checksum_xxhash128,
            ..Default::default()
        };
        Ok(S3Response::new(output))
    }

    #[tracing::instrument]
    async fn head_bucket(&self, req: S3Request<HeadBucketInput>) -> S3Result<S3Response<HeadBucketOutput>> {
        let input = req.input;
        let path = self.get_bucket_path(&input.bucket)?;

        if !path.exists() {
            return Err(s3_error!(NoSuchBucket));
        }

        Ok(S3Response::new(HeadBucketOutput::default()))
    }

    #[tracing::instrument]
    async fn head_object(&self, req: S3Request<HeadObjectInput>) -> S3Result<S3Response<HeadObjectOutput>> {
        let input = req.input;
        let path = self.get_object_path(&input.bucket, &input.key)?;

        let object_guard = self.lock_object_read(&input.bucket, &input.key).await;
        if !path.exists() {
            if self.get_bucket_path(&input.bucket)?.exists().not() {
                return Err(s3_error!(NoSuchBucket));
            }
            return Err(s3_error!(NoSuchKey));
        }

        let file_metadata = try_!(fs::metadata(path).await);
        if file_metadata.is_dir() {
            return Err(s3_error!(NoSuchKey));
        }
        let last_modified = Timestamp::from(try_!(file_metadata.modified()));
        let file_len = file_metadata.len();

        let obj_attrs = self.load_object_attributes(&input.bucket, &input.key, None).await?;

        let info = self.load_internal_info(&input.bucket, &input.key).await?;

        let md5_sum = match info.as_ref().and_then(crate::checksum::load_e_tag) {
            Some(e_tag) => e_tag,
            None => self.get_md5_sum(&input.bucket, &input.key).await?,
        };

        let checksum = match &info {
            Some(info) => crate::checksum::from_internal_info(info),
            _ => default(),
        };
        drop(object_guard);

        #[allow(clippy::redundant_closure_for_method_calls)]
        let output = HeadObjectOutput {
            content_length: Some(try_!(i64::try_from(file_len))),
            content_type: obj_attrs.as_ref().and_then(|a| a.content_type.clone()),
            content_encoding: obj_attrs.as_ref().and_then(|a| a.content_encoding.clone()),
            content_disposition: obj_attrs.as_ref().and_then(|a| a.content_disposition.clone()),
            content_language: obj_attrs.as_ref().and_then(|a| a.content_language.clone()),
            cache_control: obj_attrs.as_ref().and_then(|a| a.cache_control.clone()),
            expires: obj_attrs.as_ref().and_then(|a| a.expires.clone()),
            website_redirect_location: obj_attrs.as_ref().and_then(|a| a.website_redirect_location.clone()),
            last_modified: Some(last_modified),
            metadata: obj_attrs.as_ref().and_then(|a| a.user_metadata.clone()),
            e_tag: Some(ETag::Strong(md5_sum)),
            checksum_crc32: checksum.checksum_crc32,
            checksum_crc32c: checksum.checksum_crc32c,
            checksum_sha1: checksum.checksum_sha1,
            checksum_sha256: checksum.checksum_sha256,
            checksum_crc64nvme: checksum.checksum_crc64nvme,
            checksum_sha512: checksum.checksum_sha512,
            checksum_md5: checksum.checksum_md5,
            checksum_xxhash64: checksum.checksum_xxhash64,
            checksum_xxhash3: checksum.checksum_xxhash3,
            checksum_xxhash128: checksum.checksum_xxhash128,
            ..Default::default()
        };
        Ok(S3Response::new(output))
    }

    #[tracing::instrument]
    async fn list_buckets(&self, _: S3Request<ListBucketsInput>) -> S3Result<S3Response<ListBucketsOutput>> {
        let mut buckets: Vec<Bucket> = Vec::new();
        let mut iter = try_!(fs::read_dir(&self.root).await);
        while let Some(entry) = try_!(iter.next_entry().await) {
            let file_type = try_!(entry.file_type().await);
            if file_type.is_dir().not() {
                continue;
            }

            let file_name = entry.file_name();
            let Some(name) = file_name.to_str() else { continue };
            if s3s::path::check_bucket_name(name).not() {
                continue;
            }

            let file_meta = try_!(entry.metadata().await);
            // Not all filesystems/mounts provide all file attributes like created timestamp,
            // therefore we try to fallback to modified if possible.
            // See https://github.com/Nugine/s3s/pull/22 for more details.
            let created_or_modified_date = Timestamp::from(try_!(file_meta.created().or(file_meta.modified())));

            let bucket = Bucket {
                creation_date: Some(created_or_modified_date),
                name: Some(name.to_owned()),
                bucket_region: None,
                bucket_arn: None,
            };
            buckets.push(bucket);
        }

        let output = ListBucketsOutput {
            buckets: Some(buckets),
            owner: None,
            ..Default::default()
        };
        Ok(S3Response::new(output))
    }

    #[tracing::instrument]
    async fn list_objects(&self, req: S3Request<ListObjectsInput>) -> S3Result<S3Response<ListObjectsOutput>> {
        let v2_resp = self.list_objects_v2(req.map_input(Into::into)).await?;

        Ok(v2_resp.map_output(|v2| ListObjectsOutput {
            contents: v2.contents,
            common_prefixes: v2.common_prefixes,
            delimiter: v2.delimiter,
            encoding_type: v2.encoding_type,
            name: v2.name,
            prefix: v2.prefix,
            max_keys: v2.max_keys,
            is_truncated: v2.is_truncated,
            next_marker: v2.next_continuation_token,
            ..Default::default()
        }))
    }

    #[tracing::instrument]
    async fn list_objects_v2(&self, req: S3Request<ListObjectsV2Input>) -> S3Result<S3Response<ListObjectsV2Output>> {
        let input = req.input;
        let path = self.get_bucket_path(&input.bucket)?;

        if path.exists().not() {
            return Err(s3_error!(NoSuchBucket));
        }

        let delimiter = input.delimiter.as_deref();
        let prefix = input.prefix.as_deref().unwrap_or("").trim_start_matches('/');
        let max_keys = input.max_keys.unwrap_or(1000);

        // Collect all matching objects and common prefixes
        let mut objects: Vec<Object> = default();
        let mut common_prefixes = std::collections::BTreeSet::new();

        if let Some(delimiter) = delimiter {
            self.list_objects_with_delimiter(&path, prefix, delimiter, &mut objects, &mut common_prefixes)
                .await?;
        } else {
            self.list_objects_recursive(&path, prefix, &mut objects).await?;
        }

        // Sort before filtering and limiting
        objects.sort_by(|lhs, rhs| {
            let lhs_key = lhs.key.as_deref().unwrap_or("");
            let rhs_key = rhs.key.as_deref().unwrap_or("");
            lhs_key.cmp(rhs_key)
        });

        let start_after = match (input.continuation_token.as_deref(), input.start_after.as_deref()) {
            (Some(ct), Some(sa)) => Some(if ct >= sa { ct } else { sa }),
            (Some(ct), None) => Some(ct),
            (None, Some(sa)) => Some(sa),
            (None, None) => None,
        };

        // Filter out objects and common prefixes at or before the resume point
        if let Some(marker) = start_after {
            objects.retain(|obj| obj.key.as_deref().unwrap_or("") > marker);
            common_prefixes.retain(|cp| cp.as_str() > marker);
        }

        // Convert common_prefixes to sorted list
        let common_prefixes_list: Vec<CommonPrefix> = common_prefixes
            .into_iter()
            .map(|prefix| CommonPrefix { prefix: Some(prefix) })
            .collect();

        // Limit results to max_keys by interleaving objects and common_prefixes
        let mut result_objects = Vec::new();
        let mut result_prefixes = Vec::new();
        let mut total_count = 0;
        let max_keys_usize = usize::try_from(max_keys).unwrap_or(1000);
        let mut last_key: Option<String> = None;

        let mut obj_idx = 0;
        let mut prefix_idx = 0;

        while total_count < max_keys_usize {
            let obj_key = objects.get(obj_idx).and_then(|o| o.key.as_deref());
            let prefix_key = common_prefixes_list.get(prefix_idx).and_then(|p| p.prefix.as_deref());

            match (obj_key, prefix_key) {
                (Some(ok), Some(pk)) => {
                    if ok < pk {
                        last_key = Some(ok.to_owned());
                        result_objects.push(objects[obj_idx].clone());
                        obj_idx += 1;
                    } else {
                        last_key = Some(pk.to_owned());
                        result_prefixes.push(common_prefixes_list[prefix_idx].clone());
                        prefix_idx += 1;
                    }
                    total_count += 1;
                }
                (Some(ok), None) => {
                    last_key = Some(ok.to_owned());
                    result_objects.push(objects[obj_idx].clone());
                    obj_idx += 1;
                    total_count += 1;
                }
                (None, Some(pk)) => {
                    last_key = Some(pk.to_owned());
                    result_prefixes.push(common_prefixes_list[prefix_idx].clone());
                    prefix_idx += 1;
                    total_count += 1;
                }
                (None, None) => break,
            }
        }

        let is_truncated = max_keys_usize > 0 && (obj_idx < objects.len() || prefix_idx < common_prefixes_list.len());
        let key_count = try_!(i32::try_from(total_count));
        let next_continuation_token = if is_truncated {
            last_key.or_else(|| {
                let obj_key = objects.get(obj_idx).and_then(|o| o.key.clone());
                let prefix_key = common_prefixes_list.get(prefix_idx).and_then(|p| p.prefix.clone());
                match (obj_key, prefix_key) {
                    (Some(ok), Some(pk)) => Some(if ok < pk { ok } else { pk }),
                    (Some(ok), None) => Some(ok),
                    (None, Some(pk)) => Some(pk),
                    (None, None) => None,
                }
            })
        } else {
            None
        };

        // Listed objects carry the ETag the PUT stored, as S3 does; a client that
        // reads ETags from a listing (conditional writes, consistency checks) needs it.
        let keys = result_objects.iter().filter_map(|object| object.key.as_deref());
        let e_tags = self.load_e_tags(&input.bucket, keys).await?;
        for (object, e_tag) in result_objects.iter_mut().zip(e_tags) {
            object.e_tag = e_tag.map(ETag::Strong);
        }

        // Under encoding-type=url, S3 returns every key and common prefix
        // URL-encoded and clients decode `+` as a space, so a raw `+` would
        // read back as a different key.
        if input.encoding_type.as_ref().is_some_and(|e| e.as_str() == EncodingType::URL) {
            for object in &mut result_objects {
                if let Some(key) = object.key.as_mut() {
                    *key = url_encode_listed(key);
                }
            }
            for prefix in &mut result_prefixes {
                if let Some(p) = prefix.prefix.as_mut() {
                    *p = url_encode_listed(p);
                }
            }
        }

        let contents = result_objects.is_empty().not().then_some(result_objects);
        let common_prefixes = result_prefixes.is_empty().not().then_some(result_prefixes);

        let output = ListObjectsV2Output {
            key_count: Some(key_count),
            max_keys: Some(max_keys),
            is_truncated: Some(is_truncated),
            contents,
            common_prefixes,
            continuation_token: input.continuation_token,
            next_continuation_token,
            delimiter: input.delimiter,
            encoding_type: input.encoding_type,
            name: Some(input.bucket),
            prefix: input.prefix,
            start_after: input.start_after,
            ..Default::default()
        };
        Ok(S3Response::new(output))
    }

    #[tracing::instrument]
    async fn put_object(&self, req: S3Request<PutObjectInput>) -> S3Result<S3Response<PutObjectOutput>> {
        use crate::fs::ObjectAttributes;

        let mut input = req.input;
        if let Some(ref storage_class) = input.storage_class {
            let is_valid = ["STANDARD", "REDUCED_REDUNDANCY"].contains(&storage_class.as_str());
            if !is_valid {
                return Err(s3_error!(InvalidStorageClass));
            }
        }

        let PutObjectInput {
            body,
            bucket,
            key,
            metadata,
            content_length,
            content_md5,
            content_encoding,
            content_type,
            content_disposition,
            content_language,
            cache_control,
            expires,
            website_redirect_location,
            if_match,
            if_none_match,
            ..
        } = input;

        let Some(body) = body else { return Err(s3_error!(IncompleteBody)) };

        // If-None-Match: * means "only create if the object doesn't exist".
        // If-Match: <etag> means "only overwrite if ETag matches" (CAS).
        // Checked again under the object's write lock before publishing; this early refusal only
        // saves streaming a body that cannot be stored.
        let object_path = self.get_object_path(&bucket, &key)?;
        self.check_write_conditions(&bucket, &key, &object_path, if_none_match.as_ref(), if_match.as_ref())
            .await?;

        let mut checksum: s3s::checksum::ChecksumHasher = default();
        if input.checksum_crc32.is_some() {
            checksum.crc32 = Some(default());
        }
        if input.checksum_crc32c.is_some() {
            checksum.crc32c = Some(default());
        }
        if input.checksum_sha1.is_some() {
            checksum.sha1 = Some(default());
        }
        if input.checksum_sha256.is_some() {
            checksum.sha256 = Some(default());
        }
        if input.checksum_crc64nvme.is_some() {
            checksum.crc64nvme = Some(default());
        }
        if input.checksum_sha512.is_some() {
            checksum.sha512 = Some(default());
        }
        if input.checksum_md5.is_some() {
            checksum.md5 = Some(default());
        }
        if input.checksum_xxhash64.is_some() {
            checksum.xxhash64 = Some(default());
        }
        if input.checksum_xxhash3.is_some() {
            checksum.xxhash3 = Some(default());
        }
        if input.checksum_xxhash128.is_some() {
            checksum.xxhash128 = Some(default());
        }
        if let Some(alg) = input.checksum_algorithm {
            match alg.as_str() {
                ChecksumAlgorithm::CRC32 => checksum.crc32 = Some(default()),
                ChecksumAlgorithm::CRC32C => checksum.crc32c = Some(default()),
                ChecksumAlgorithm::SHA1 => checksum.sha1 = Some(default()),
                ChecksumAlgorithm::SHA256 => checksum.sha256 = Some(default()),
                ChecksumAlgorithm::CRC64NVME => checksum.crc64nvme = Some(default()),
                ChecksumAlgorithm::SHA512 => checksum.sha512 = Some(default()),
                ChecksumAlgorithm::MD5 => checksum.md5 = Some(default()),
                ChecksumAlgorithm::XXHASH64 => checksum.xxhash64 = Some(default()),
                ChecksumAlgorithm::XXHASH3 => checksum.xxhash3 = Some(default()),
                ChecksumAlgorithm::XXHASH128 => checksum.xxhash128 = Some(default()),
                _ => return Err(s3_error!(NotImplemented, "Unsupported checksum algorithm")),
            }
        }

        if key.ends_with('/') {
            if let Some(len) = content_length
                && len > 0
            {
                return Err(s3_error!(UnexpectedContent, "Unexpected request body when creating a directory object."));
            }
            try_!(fs::create_dir_all(&object_path).await);
            let output = PutObjectOutput::default();
            return Ok(S3Response::new(output));
        }

        let mut file_writer = self.prepare_file_write(&object_path).await?;

        let mut md5_hash = Md5::new();
        let stream = body.inspect_ok(|bytes| {
            md5_hash.update(bytes.as_ref());
            checksum.update(bytes.as_ref());
        });
        let size = copy_bytes(stream, file_writer.writer()).await?;

        let md5_sum = hex(md5_hash.finalize());

        if let Some(content_md5) = content_md5 {
            let content_md5 = base64_simd::STANDARD
                .decode_to_vec(content_md5)
                .map_err(|_| s3_error!(InvalidArgument))?;
            let content_md5 = hex(content_md5);
            if content_md5 != md5_sum {
                return Err(s3_error!(BadDigest, "content_md5 mismatch"));
            }
        }

        let checksum = checksum.finalize();

        if let Some(trailers) = req.trailing_headers
            && let Some(trailers) = trailers.take()
        {
            if let Some(crc32) = trailers.get("x-amz-checksum-crc32") {
                input.checksum_crc32 = Some(crc32.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(crc32c) = trailers.get("x-amz-checksum-crc32c") {
                input.checksum_crc32c = Some(crc32c.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(sha1) = trailers.get("x-amz-checksum-sha1") {
                input.checksum_sha1 = Some(sha1.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(sha256) = trailers.get("x-amz-checksum-sha256") {
                input.checksum_sha256 = Some(sha256.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(crc64nvme) = trailers.get("x-amz-checksum-crc64nvme") {
                input.checksum_crc64nvme = Some(crc64nvme.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(sha512) = trailers.get("x-amz-checksum-sha512") {
                input.checksum_sha512 = Some(sha512.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(md5) = trailers.get("x-amz-checksum-md5") {
                input.checksum_md5 = Some(md5.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(xxhash64) = trailers.get("x-amz-checksum-xxhash64") {
                input.checksum_xxhash64 = Some(xxhash64.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(xxhash3) = trailers.get("x-amz-checksum-xxhash3") {
                input.checksum_xxhash3 = Some(xxhash3.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(xxhash128) = trailers.get("x-amz-checksum-xxhash128") {
                input.checksum_xxhash128 = Some(xxhash128.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
        }

        if checksum.checksum_crc32 != input.checksum_crc32 {
            return Err(s3_error!(
                BadDigest,
                "checksum_crc32 mismatch: expected `{}`, got `{}`",
                input.checksum_crc32.unwrap_or_default(),
                checksum.checksum_crc32.unwrap_or_default()
            ));
        }
        if checksum.checksum_crc32c != input.checksum_crc32c {
            return Err(s3_error!(BadDigest, "checksum_crc32c mismatch"));
        }
        if checksum.checksum_sha1 != input.checksum_sha1 {
            return Err(s3_error!(BadDigest, "checksum_sha1 mismatch"));
        }
        if checksum.checksum_sha256 != input.checksum_sha256 {
            return Err(s3_error!(BadDigest, "checksum_sha256 mismatch"));
        }
        if checksum.checksum_crc64nvme != input.checksum_crc64nvme {
            return Err(s3_error!(BadDigest, "checksum_crc64nvme mismatch"));
        }
        if checksum.checksum_sha512 != input.checksum_sha512 {
            return Err(s3_error!(BadDigest, "checksum_sha512 mismatch"));
        }
        if checksum.checksum_md5 != input.checksum_md5 {
            return Err(s3_error!(BadDigest, "checksum_md5 mismatch"));
        }
        if checksum.checksum_xxhash64 != input.checksum_xxhash64 {
            return Err(s3_error!(BadDigest, "checksum_xxhash64 mismatch"));
        }
        if checksum.checksum_xxhash3 != input.checksum_xxhash3 {
            return Err(s3_error!(BadDigest, "checksum_xxhash3 mismatch"));
        }
        if checksum.checksum_xxhash128 != input.checksum_xxhash128 {
            return Err(s3_error!(BadDigest, "checksum_xxhash128 mismatch"));
        }

        let body_file = file_writer.stage().await?;

        // Save object attributes (including user metadata and standard attributes)
        let mut obj_attrs = ObjectAttributes {
            user_metadata: metadata,
            content_encoding,
            content_type,
            content_disposition,
            content_language,
            cache_control,
            expires: None,
            website_redirect_location,
            checksum_algorithm: None,
            checksum_type: None,
        };
        obj_attrs.expires = expires;
        let attrs_file = self.stage_object_attributes(&bucket, &key, &obj_attrs).await?;

        let mut info: InternalInfo = default();
        crate::checksum::save_e_tag(&mut info, &md5_sum);
        crate::checksum::modify_internal_info(&mut info, &checksum);
        let info_file = self.stage_internal_info(&bucket, &key, &info).await?;

        let object_guard = self.lock_object_write(&bucket, &key).await;
        self.check_write_conditions(&bucket, &key, &object_path, if_none_match.as_ref(), if_match.as_ref())
            .await?;
        crate::fs::publish(object_guard, vec![body_file, attrs_file, info_file]).await?;

        debug!(path = %object_path.display(), ?size, %md5_sum, ?checksum, "write file");

        let output = PutObjectOutput {
            e_tag: Some(ETag::Strong(md5_sum)),
            checksum_crc32: checksum.checksum_crc32,
            checksum_crc32c: checksum.checksum_crc32c,
            checksum_sha1: checksum.checksum_sha1,
            checksum_sha256: checksum.checksum_sha256,
            checksum_crc64nvme: checksum.checksum_crc64nvme,
            checksum_sha512: checksum.checksum_sha512,
            checksum_md5: checksum.checksum_md5,
            checksum_xxhash64: checksum.checksum_xxhash64,
            checksum_xxhash3: checksum.checksum_xxhash3,
            checksum_xxhash128: checksum.checksum_xxhash128,
            ..Default::default()
        };
        Ok(S3Response::new(output))
    }

    #[tracing::instrument]
    async fn create_multipart_upload(
        &self,
        req: S3Request<CreateMultipartUploadInput>,
    ) -> S3Result<S3Response<CreateMultipartUploadOutput>> {
        use crate::fs::ObjectAttributes;

        let input = req.input;
        if let Some(checksum_type) = input.checksum_type.as_ref()
            && checksum_type.as_str() != ChecksumType::FULL_OBJECT
        {
            return Err(s3_error!(NotImplemented, "Unsupported multipart checksum type"));
        }

        let upload_id = self.create_upload_id(req.credentials.as_ref()).await?;
        let checksum_algorithm = input.checksum_algorithm.as_ref().map(|x| x.as_str().to_owned());
        let checksum_type = input.checksum_type.as_ref().map(|x| x.as_str().to_owned());

        // Save object attributes (including user metadata and standard attributes)
        let mut obj_attrs = ObjectAttributes {
            user_metadata: input.metadata,
            content_encoding: input.content_encoding,
            content_type: input.content_type,
            content_disposition: input.content_disposition,
            content_language: input.content_language,
            cache_control: input.cache_control,
            expires: None,
            website_redirect_location: input.website_redirect_location,
            checksum_algorithm,
            checksum_type,
        };
        obj_attrs.expires = input.expires;
        self.save_object_attributes(&input.bucket, &input.key, &obj_attrs, Some(upload_id))
            .await?;

        let output = CreateMultipartUploadOutput {
            bucket: Some(input.bucket),
            key: Some(input.key),
            upload_id: Some(upload_id.to_string()),
            ..Default::default()
        };

        Ok(S3Response::new(output))
    }

    #[tracing::instrument]
    async fn upload_part(&self, req: S3Request<UploadPartInput>) -> S3Result<S3Response<UploadPartOutput>> {
        let mut input = req.input;
        let trailing_headers = req.trailing_headers;

        if input.part_number > 10_000 {
            return Err(s3_error!(
                InvalidArgument,
                "Part number must be an integer between 1 and 10000, inclusive"
            ));
        }

        let body = input.body.take().ok_or_else(|| s3_error!(IncompleteBody))?;

        let upload_id = Uuid::parse_str(&input.upload_id).map_err(|_| s3_error!(InvalidRequest))?;
        if self.verify_upload_id(req.credentials.as_ref(), &upload_id).await?.not() {
            return Err(s3_error!(AccessDenied));
        }

        let upload_attrs = self
            .load_object_attributes(&input.bucket, &input.key, Some(upload_id))
            .await?;

        let file_path = self.resolve_upload_part_path(upload_id, input.part_number)?;

        let mut expected_checksum = s3s::dto::Checksum {
            checksum_crc32: input.checksum_crc32.clone(),
            checksum_crc32c: input.checksum_crc32c.clone(),
            checksum_sha1: input.checksum_sha1.clone(),
            checksum_sha256: input.checksum_sha256.clone(),
            checksum_crc64nvme: input.checksum_crc64nvme.clone(),
            checksum_sha512: input.checksum_sha512.clone(),
            checksum_md5: input.checksum_md5.clone(),
            checksum_xxhash64: input.checksum_xxhash64.clone(),
            checksum_xxhash3: input.checksum_xxhash3.clone(),
            checksum_xxhash128: input.checksum_xxhash128.clone(),
            ..Default::default()
        };

        let mut checksum: s3s::checksum::ChecksumHasher = default();
        enable_expected_checksums(&mut checksum, &expected_checksum);
        if let Some(algorithm) = upload_attrs.as_ref().and_then(|attrs| attrs.checksum_algorithm.as_deref()) {
            enable_checksum_algorithm(&mut checksum, algorithm)?;
        }
        if let Some(algorithm) = input.checksum_algorithm.as_ref() {
            enable_checksum_algorithm(&mut checksum, algorithm.as_str())?;
        }

        let mut md5_hash = Md5::new();
        let stream = body.inspect_ok(|bytes| {
            md5_hash.update(bytes.as_ref());
            checksum.update(bytes.as_ref());
        });

        let mut file_writer = self.prepare_file_write(&file_path).await?;
        let size = copy_bytes(stream, file_writer.writer()).await?;

        let md5_sum = hex(md5_hash.finalize());

        if let Some(trailers) = trailing_headers
            && let Some(trailers) = trailers.take()
        {
            if let Some(crc32) = trailers.get("x-amz-checksum-crc32") {
                expected_checksum.checksum_crc32 = Some(crc32.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(crc32c) = trailers.get("x-amz-checksum-crc32c") {
                expected_checksum.checksum_crc32c = Some(crc32c.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(sha1) = trailers.get("x-amz-checksum-sha1") {
                expected_checksum.checksum_sha1 = Some(sha1.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(sha256) = trailers.get("x-amz-checksum-sha256") {
                expected_checksum.checksum_sha256 = Some(sha256.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(crc64nvme) = trailers.get("x-amz-checksum-crc64nvme") {
                expected_checksum.checksum_crc64nvme =
                    Some(crc64nvme.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(sha512) = trailers.get("x-amz-checksum-sha512") {
                expected_checksum.checksum_sha512 = Some(sha512.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(md5) = trailers.get("x-amz-checksum-md5") {
                expected_checksum.checksum_md5 = Some(md5.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(xxhash64) = trailers.get("x-amz-checksum-xxhash64") {
                expected_checksum.checksum_xxhash64 = Some(xxhash64.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(xxhash3) = trailers.get("x-amz-checksum-xxhash3") {
                expected_checksum.checksum_xxhash3 = Some(xxhash3.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
            if let Some(xxhash128) = trailers.get("x-amz-checksum-xxhash128") {
                expected_checksum.checksum_xxhash128 =
                    Some(xxhash128.to_str().map_err(|_| s3_error!(InvalidArgument))?.to_owned());
            }
        }

        let checksum = checksum.finalize();

        if let Some(field) = checksum_mismatch(&checksum, &expected_checksum) {
            return Err(s3_error!(BadDigest, "{} mismatch", field));
        }

        file_writer.done().await?;

        let mut info: InternalInfo = default();
        crate::checksum::save_e_tag(&mut info, &md5_sum);
        crate::checksum::modify_internal_info(&mut info, &checksum);
        self.save_upload_part_info(upload_id, input.part_number, &info).await?;

        debug!(path = %file_path.display(), ?size, %md5_sum, "write file");

        let output = UploadPartOutput {
            e_tag: Some(ETag::Strong(md5_sum)),
            checksum_crc32: checksum.checksum_crc32,
            checksum_crc32c: checksum.checksum_crc32c,
            checksum_sha1: checksum.checksum_sha1,
            checksum_sha256: checksum.checksum_sha256,
            checksum_crc64nvme: checksum.checksum_crc64nvme,
            checksum_sha512: checksum.checksum_sha512,
            checksum_md5: checksum.checksum_md5,
            checksum_xxhash64: checksum.checksum_xxhash64,
            checksum_xxhash3: checksum.checksum_xxhash3,
            checksum_xxhash128: checksum.checksum_xxhash128,
            ..Default::default()
        };
        Ok(S3Response::new(output))
    }

    #[tracing::instrument]
    async fn upload_part_copy(&self, req: S3Request<UploadPartCopyInput>) -> S3Result<S3Response<UploadPartCopyOutput>> {
        let input = req.input;

        let upload_id = Uuid::parse_str(&input.upload_id).map_err(|_| s3_error!(InvalidRequest))?;
        let part_number = input.part_number;
        if self.verify_upload_id(req.credentials.as_ref(), &upload_id).await?.not() {
            return Err(s3_error!(AccessDenied));
        }

        let upload_attrs = self
            .load_object_attributes(&input.bucket, &input.key, Some(upload_id))
            .await?;

        let (src_bucket, src_key) = match input.copy_source {
            CopySource::AccessPoint { .. } | CopySource::Outpost { .. } => return Err(s3_error!(NotImplemented)),
            CopySource::Bucket { ref bucket, ref key, .. } => (bucket, key),
        };
        let src_path = self.get_object_path(src_bucket, src_key)?;
        let dst_path = self.resolve_upload_part_path(upload_id, part_number)?;

        let src_guard = self.lock_object_read(src_bucket, src_key).await;
        let mut src_file = fs::File::open(&src_path).await.map_err(|e| s3_error!(e, NoSuchKey))?;
        drop(src_guard);
        let file_len = try_!(src_file.metadata().await).len();

        let (start, content_length) = if let Some(copy_range) = &input.copy_source_range {
            if !copy_range.starts_with("bytes=") {
                return Err(s3_error!(InvalidArgument));
            }
            let range = &copy_range["bytes=".len()..];
            let parts: Vec<&str> = range.split('-').collect();
            if parts.len() != 2 {
                return Err(s3_error!(InvalidArgument));
            }

            let start: u64 = parts[0].parse().map_err(|_| s3_error!(InvalidArgument))?;
            let end_inclusive = if parts[1].is_empty() {
                file_len.saturating_sub(1)
            } else {
                parts[1].parse().map_err(|_| s3_error!(InvalidArgument))?
            };
            if start > end_inclusive || start >= file_len || end_inclusive >= file_len {
                return Err(s3_error!(InvalidRange));
            }
            let content_length = end_inclusive - start + 1;
            (start, content_length)
        } else {
            (0, file_len)
        };
        let content_length_usize = try_!(usize::try_from(content_length));

        let _ = try_!(src_file.seek(io::SeekFrom::Start(start)).await);
        let body = StreamingBlob::wrap(file_stream(src_file, content_length_usize));

        let expected_checksum: s3s::dto::Checksum = default();

        let mut checksum: s3s::checksum::ChecksumHasher = default();
        enable_expected_checksums(&mut checksum, &expected_checksum);
        if let Some(algorithm) = upload_attrs.as_ref().and_then(|attrs| attrs.checksum_algorithm.as_deref()) {
            enable_checksum_algorithm(&mut checksum, algorithm)?;
        }

        let mut md5_hash = Md5::new();
        let stream = body.inspect_ok(|bytes| {
            md5_hash.update(bytes.as_ref());
            checksum.update(bytes.as_ref());
        });

        let mut file_writer = self.prepare_file_write(&dst_path).await?;
        let size = copy_bytes(stream, file_writer.writer()).await?;
        file_writer.done().await?;

        let md5_sum = hex(md5_hash.finalize());
        let checksum = checksum.finalize();

        if let Some(field) = checksum_mismatch(&checksum, &expected_checksum) {
            return Err(s3_error!(BadDigest, "{} mismatch", field));
        }

        let mut info: InternalInfo = default();
        crate::checksum::save_e_tag(&mut info, &md5_sum);
        crate::checksum::modify_internal_info(&mut info, &checksum);
        self.save_upload_part_info(upload_id, part_number, &info).await?;

        debug!(path = %dst_path.display(), ?size, %md5_sum, "write file");

        let output = UploadPartCopyOutput {
            copy_part_result: Some(CopyPartResult {
                e_tag: Some(ETag::Strong(md5_sum)),
                checksum_crc32: checksum.checksum_crc32,
                checksum_crc32c: checksum.checksum_crc32c,
                checksum_sha1: checksum.checksum_sha1,
                checksum_sha256: checksum.checksum_sha256,
                checksum_crc64nvme: checksum.checksum_crc64nvme,
                checksum_sha512: checksum.checksum_sha512,
                checksum_md5: checksum.checksum_md5,
                checksum_xxhash64: checksum.checksum_xxhash64,
                checksum_xxhash3: checksum.checksum_xxhash3,
                checksum_xxhash128: checksum.checksum_xxhash128,
                ..Default::default()
            }),
            ..Default::default()
        };

        Ok(S3Response::new(output))
    }

    #[tracing::instrument]
    async fn list_parts(&self, req: S3Request<ListPartsInput>) -> S3Result<S3Response<ListPartsOutput>> {
        let ListPartsInput {
            bucket, key, upload_id, ..
        } = req.input;

        let upload_uuid = Uuid::parse_str(&upload_id).map_err(|_| s3_error!(InvalidRequest))?;

        let mut parts: Vec<Part> = Vec::new();
        let mut iter = try_!(fs::read_dir(&self.root).await);

        let prefix = format!(".upload_id-{upload_id}");

        while let Some(entry) = try_!(iter.next_entry().await) {
            let file_type = try_!(entry.file_type().await);
            if file_type.is_file().not() {
                continue;
            }

            let file_name = entry.file_name();
            let Some(name) = file_name.to_str() else { continue };

            let Some(part_segment) = name.strip_prefix(&prefix) else { continue };
            let Some(part_number) = part_segment.strip_prefix(".part-") else { continue };
            let part_number = part_number.parse::<i32>().unwrap();

            let file_meta = try_!(entry.metadata().await);
            let last_modified = Timestamp::from(try_!(file_meta.modified()));
            let size = try_!(i64::try_from(file_meta.len()));
            let part_info = self.load_upload_part_info(upload_uuid, part_number).await?;
            let checksum = part_info.as_ref().map_or_else(default, crate::checksum::from_internal_info);
            let e_tag = part_info.as_ref().and_then(crate::checksum::load_e_tag).map(ETag::Strong);

            let part = Part {
                checksum_crc32: checksum.checksum_crc32,
                checksum_crc32c: checksum.checksum_crc32c,
                checksum_sha1: checksum.checksum_sha1,
                checksum_sha256: checksum.checksum_sha256,
                checksum_crc64nvme: checksum.checksum_crc64nvme,
                checksum_sha512: checksum.checksum_sha512,
                checksum_md5: checksum.checksum_md5,
                checksum_xxhash64: checksum.checksum_xxhash64,
                checksum_xxhash3: checksum.checksum_xxhash3,
                checksum_xxhash128: checksum.checksum_xxhash128,
                e_tag,
                last_modified: Some(last_modified),
                part_number: Some(part_number),
                size: Some(size),
            };
            parts.push(part);
        }

        let output = ListPartsOutput {
            bucket: Some(bucket),
            key: Some(key),
            upload_id: Some(upload_id),
            parts: Some(parts),
            ..Default::default()
        };
        Ok(S3Response::new(output))
    }

    #[tracing::instrument]
    async fn complete_multipart_upload(
        &self,
        req: S3Request<CompleteMultipartUploadInput>,
    ) -> S3Result<S3Response<CompleteMultipartUploadOutput>> {
        let CompleteMultipartUploadInput {
            multipart_upload,
            bucket,
            key,
            upload_id,
            if_match,
            if_none_match,
            checksum_crc32,
            checksum_crc32c,
            checksum_sha1,
            checksum_sha256,
            checksum_crc64nvme,
            checksum_sha512,
            checksum_md5,
            checksum_xxhash64,
            checksum_xxhash3,
            checksum_xxhash128,
            checksum_type,
            ..
        } = req.input;

        let Some(multipart_upload) = multipart_upload else { return Err(s3_error!(InvalidPart)) };

        let parts_count = multipart_upload.parts.as_ref().map_or(0, Vec::len);
        if parts_count == 0 {
            return Err(s3_error!(InvalidPart, "You must specify at least one part"));
        }

        let upload_id = Uuid::parse_str(&upload_id).map_err(|_| s3_error!(InvalidRequest))?;
        if self.verify_upload_id(req.credentials.as_ref(), &upload_id).await?.not() {
            return Err(s3_error!(AccessDenied));
        }

        if let Some(checksum_type) = checksum_type.as_ref()
            && checksum_type.as_str() != ChecksumType::FULL_OBJECT
        {
            return Err(s3_error!(NotImplemented, "Unsupported multipart checksum type"));
        }

        let upload_attrs = self.load_object_attributes(&bucket, &key, Some(upload_id)).await?;
        if let Some(stored_checksum_type) = upload_attrs.as_ref().and_then(|attrs| attrs.checksum_type.as_deref())
            && stored_checksum_type != ChecksumType::FULL_OBJECT
        {
            return Err(s3_error!(NotImplemented, "Unsupported multipart checksum type"));
        }

        // Checked again under the object's write lock before publishing; this early refusal only
        // saves assembling an object that cannot be stored.
        let object_path = self.get_object_path(&bucket, &key)?;
        self.check_write_conditions(&bucket, &key, &object_path, if_none_match.as_ref(), if_match.as_ref())
            .await?;

        let expected_checksum = s3s::dto::Checksum {
            checksum_crc32,
            checksum_crc32c,
            checksum_sha1,
            checksum_sha256,
            checksum_crc64nvme,
            checksum_sha512,
            checksum_md5,
            checksum_xxhash64,
            checksum_xxhash3,
            checksum_xxhash128,
            ..Default::default()
        };

        let mut checksum: s3s::checksum::ChecksumHasher = default();
        enable_expected_checksums(&mut checksum, &expected_checksum);
        if let Some(algorithm) = upload_attrs.as_ref().and_then(|attrs| attrs.checksum_algorithm.as_deref()) {
            enable_checksum_algorithm(&mut checksum, algorithm)?;
        }

        let mut file_writer = self.prepare_file_write(&object_path).await?;

        let mut cnt: i32 = 0;
        let total_parts_cnt = i32::try_from(parts_count).expect("total number of parts must be <= 10000.");

        let mut part_md5_hashes: Vec<[u8; 16]> = Vec::new();
        let mut completed_parts = Vec::with_capacity(parts_count);
        let mut buf = vec![0u8; 65536];

        for part in multipart_upload.parts.into_iter().flatten() {
            let part_number = part
                .part_number
                .ok_or_else(|| s3_error!(InvalidRequest, "missing part number"))?;
            cnt += 1;
            if part_number != cnt {
                return Err(s3_error!(InvalidRequest, "invalid part order"));
            }

            let part_path = self.resolve_upload_part_path(upload_id, part_number)?;
            let part_info = self.load_upload_part_info(upload_id, part_number).await?;
            let saved_checksum = part_info.as_ref().map_or_else(default, crate::checksum::from_internal_info);
            let expected_part_checksum = completed_part_checksum(&part);

            if let Some(field) = checksum_mismatch(&saved_checksum, &expected_part_checksum) {
                return Err(s3_error!(InvalidPart, "{} mismatch for part {}", field, part_number));
            }

            let mut reader = try_!(fs::File::open(&part_path).await);
            let mut part_md5 = Md5::new();
            let mut size: u64 = 0;
            loop {
                let nread = try_!(reader.read(&mut buf).await);
                if nread == 0 {
                    break;
                }
                part_md5.update(&buf[..nread]);
                checksum.update(&buf[..nread]);
                try_!(file_writer.writer().write_all(&buf[..nread]).await);
                size += nread as u64;
            }
            try_!(file_writer.writer().flush().await);
            part_md5_hashes.push(part_md5.finalize());

            if part_number != total_parts_cnt && size < 5 * 1024 * 1024 {
                return Err(s3_error!(EntityTooSmall));
            }

            debug!(from = %part_path.display(), tmp = %file_writer.tmp_path().display(), to = %file_writer.dest_path().display(), ?size, "write file");
            completed_parts.push((part_number, part_path));
        }

        // Compute multipart ETag: MD5 of concatenated part MD5 hashes, suffixed with part count
        let mut etag_hash = Md5::new();
        for hash in &part_md5_hashes {
            etag_hash.update(hash);
        }
        let e_tag = format!("{}-{}", hex(etag_hash.finalize()), part_md5_hashes.len());
        let checksum = checksum.finalize();
        let checksum_type = has_any_checksum(&checksum).then(|| ChecksumType::from_static(ChecksumType::FULL_OBJECT));

        if let Some(field) = checksum_mismatch(&checksum, &expected_checksum) {
            return Err(s3_error!(BadDigest, "{} mismatch", field));
        }

        let mut staged = vec![file_writer.stage().await?];
        if let Some(attrs) = &upload_attrs {
            staged.push(self.stage_object_attributes(&bucket, &key, attrs).await?);
        }
        {
            let mut info: InternalInfo = default();
            crate::checksum::save_e_tag(&mut info, &e_tag);
            crate::checksum::modify_internal_info(&mut info, &checksum);
            staged.push(self.stage_internal_info(&bucket, &key, &info).await?);
        }

        let object_guard = self.lock_object_write(&bucket, &key).await;
        self.check_write_conditions(&bucket, &key, &object_path, if_none_match.as_ref(), if_match.as_ref())
            .await?;
        crate::fs::publish(object_guard, staged).await?;

        debug!(?e_tag, path = %object_path.display(), "multipart etag");

        // The object is committed. Keep the upload ID until residue is removed so an abort can retry
        // cleanup after a failure, and never turn cleanup failure into an error response.
        let mut cleanup_failed = false;
        if let Err(err) = self.delete_metadata(&bucket, &key, Some(upload_id)) {
            cleanup_failed = true;
            warn!(%upload_id, error = ?err, "failed to delete completed multipart upload metadata");
        }
        for (part_number, part_path) in completed_parts {
            if let Err(err) = remove_file_if_exists(&part_path).await {
                cleanup_failed = true;
                warn!(
                    %upload_id,
                    part_number,
                    path = %part_path.display(),
                    error = ?err,
                    "failed to delete completed multipart upload part"
                );
            }
            if let Err(err) = self.delete_upload_part_info(upload_id, part_number).await {
                cleanup_failed = true;
                warn!(
                    %upload_id,
                    part_number,
                    error = ?err,
                    "failed to delete completed multipart upload part metadata"
                );
            }
        }
        if cleanup_failed {
            warn!(%upload_id, "retaining completed multipart upload ID because cleanup left residue");
        } else if let Err(err) = self.delete_upload_id(&upload_id).await {
            warn!(%upload_id, error = ?err, "failed to retire completed multipart upload");
        }

        let output = CompleteMultipartUploadOutput {
            // TODO: better example of AWS-like keep-alive behavior
            future: Some(Box::pin(async move {
                Ok(CompleteMultipartUploadOutput {
                    bucket: Some(bucket),
                    checksum_crc32: checksum.checksum_crc32,
                    checksum_crc32c: checksum.checksum_crc32c,
                    checksum_sha1: checksum.checksum_sha1,
                    checksum_sha256: checksum.checksum_sha256,
                    checksum_crc64nvme: checksum.checksum_crc64nvme,
                    checksum_sha512: checksum.checksum_sha512,
                    checksum_md5: checksum.checksum_md5,
                    checksum_xxhash64: checksum.checksum_xxhash64,
                    checksum_xxhash3: checksum.checksum_xxhash3,
                    checksum_xxhash128: checksum.checksum_xxhash128,
                    checksum_type,
                    key: Some(key),
                    e_tag: Some(ETag::Strong(e_tag)),
                    ..Default::default()
                })
            })),
            ..Default::default()
        };

        debug!(?output);

        Ok(S3Response::new(output))
    }

    #[tracing::instrument]
    async fn abort_multipart_upload(
        &self,
        req: S3Request<AbortMultipartUploadInput>,
    ) -> S3Result<S3Response<AbortMultipartUploadOutput>> {
        let AbortMultipartUploadInput {
            bucket, key, upload_id, ..
        } = req.input;

        let upload_id = Uuid::parse_str(&upload_id).map_err(|_| s3_error!(InvalidRequest))?;
        if self.verify_upload_id(req.credentials.as_ref(), &upload_id).await?.not() {
            return Err(s3_error!(AccessDenied));
        }

        self.delete_metadata(&bucket, &key, Some(upload_id))?;

        let prefix = format!(".upload_id-{upload_id}");
        let info_prefix = format!(".upload_part_info-{upload_id}");
        let mut iter = try_!(fs::read_dir(&self.root).await);
        while let Some(entry) = try_!(iter.next_entry().await) {
            let file_name = entry.file_name();
            let Some(name) = file_name.to_str() else { continue };

            if name.starts_with(&prefix) || name.starts_with(&info_prefix) {
                let path = entry.path();
                remove_file_if_exists(&path).await?;
            }
        }

        self.delete_upload_id(&upload_id).await?;

        debug!(bucket = %bucket, key = %key, upload_id = %upload_id, "multipart upload aborted");

        Ok(S3Response::new(AbortMultipartUploadOutput { ..Default::default() }))
    }
}

/// Percent-encodes every byte outside the unreserved set and `/`.
fn url_encode_listed(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~' | b'/') {
            out.push(char::from(b));
        } else {
            let _ = write!(out, "%{b:02X}");
        }
    }
    out
}

/// A file found by [`walk_files`].
struct ListedFile {
    key: String,
    /// Present only when the caller asked for it.
    metadata: Option<std::fs::Metadata>,
}

/// Returns the deepest directory that can hold a key starting with `prefix`, or `None` when no
/// key can.
fn listing_start(bucket_root: &Path, prefix: &str) -> io::Result<Option<PathBuf>> {
    let mut start = bucket_root.to_owned();
    let Some((parents, _)) = prefix.rsplit_once('/') else {
        return Ok(Some(start));
    };
    for name in parents.split('/') {
        // A listed key has only normal components, so `a//b` or `../a` matches none.
        let mut components = Path::new(name).components();
        if !matches!((components.next(), components.next()), (Some(Component::Normal(c)), None) if c == name) {
            return Ok(None);
        }
        start.push(name);
        // The walk does not follow symbolic links, so the start must not go through one.
        match std::fs::symlink_metadata(&start) {
            Ok(metadata) if metadata.is_dir() => {}
            Ok(_) => return Ok(None),
            Err(err) => match err.kind() {
                io::ErrorKind::NotFound | io::ErrorKind::InvalidInput | io::ErrorKind::InvalidFilename => return Ok(None),
                _ => return Err(err),
            },
        }
    }
    Ok(Some(start))
}

/// Finds every file of a bucket whose key starts with `prefix`, reading only directories that can
/// hold such a key. Returns `None` when the bucket no longer exists.
fn walk_files(
    bucket_root: &Path,
    prefix: &str,
    wants_metadata: impl Fn(&str) -> bool,
) -> io::Result<Option<(Vec<ListedFile>, usize)>> {
    let mut files = Vec::new();
    let mut dirs_read: usize = 0;
    let mut dirs: Vec<PathBuf> = Vec::new();
    match listing_start(bucket_root, prefix)? {
        Some(start) => dirs.push(start),
        None if bucket_root.try_exists()? => {}
        None => return Ok(None),
    }

    while let Some(dir) = dirs.pop() {
        let Some(entries) = skip_vanished(std::fs::read_dir(&dir))? else {
            // The caller checks that the bucket exists before the walk, but the bucket root can
            // vanish before the walk reaches it.
            if !bucket_root.try_exists()? {
                return Ok(None);
            }
            continue;
        };
        dirs_read += 1;
        for entry in entries {
            let Some(entry) = skip_vanished(entry)? else { continue };
            let Some(file_type) = skip_vanished(entry.file_type())? else {
                continue;
            };
            let path = entry.path();
            let Some(key) = path.strip_prefix(bucket_root).ok().and_then(|key| normalize_path(key, "/")) else {
                continue;
            };
            if file_type.is_dir() {
                if key.starts_with(prefix) || prefix.starts_with(&key) {
                    dirs.push(path);
                }
                continue;
            }
            if !key.starts_with(prefix) {
                continue;
            }
            let metadata = if wants_metadata(&key) {
                let Some(metadata) = skip_vanished(entry.metadata())? else {
                    continue;
                };
                Some(metadata)
            } else {
                None
            };
            files.push(ListedFile { key, metadata });
        }
    }
    Ok(Some((files, dirs_read)))
}

fn listed_object(key: String, metadata: &std::fs::Metadata) -> S3Result<Object> {
    Ok(Object {
        key: Some(key),
        last_modified: Some(Timestamp::from(try_!(metadata.modified()))),
        size: Some(try_!(i64::try_from(metadata.len()))),
        ..Default::default()
    })
}

impl FileSystem {
    async fn list_objects_recursive(&self, bucket_root: &Path, prefix: &str, objects: &mut Vec<Object>) -> S3Result<()> {
        let (root, prefix) = (bucket_root.to_owned(), prefix.to_owned());
        let walked = try_!(tokio::task::spawn_blocking(move || walk_files(&root, &prefix, |_| true)).await);
        let Some((files, _)) = try_!(walked) else {
            return Err(s3_error!(NoSuchBucket));
        };
        for file in files {
            if let Some(metadata) = &file.metadata {
                objects.push(listed_object(file.key, metadata)?);
            }
        }
        Ok(())
    }

    async fn list_objects_with_delimiter(
        &self,
        bucket_root: &Path,
        prefix: &str,
        delimiter: &str,
        objects: &mut Vec<Object>,
        common_prefixes: &mut std::collections::BTreeSet<String>,
    ) -> S3Result<()> {
        let (root, walk_prefix, walk_delimiter) = (bucket_root.to_owned(), prefix.to_owned(), delimiter.to_owned());
        let walked = try_!(
            tokio::task::spawn_blocking(move || {
                // A key with the delimiter after the prefix becomes a common prefix, which
                // carries no metadata.
                walk_files(&root, &walk_prefix, |key| !key[walk_prefix.len()..].contains(&walk_delimiter))
            })
            .await
        );
        let Some((files, _)) = try_!(walked) else {
            return Err(s3_error!(NoSuchBucket));
        };
        for file in files {
            if let Some(metadata) = &file.metadata {
                objects.push(listed_object(file.key, metadata)?);
            } else if let Some(pos) = file.key[prefix.len()..].find(delimiter) {
                common_prefixes.insert(file.key[..=prefix.len() + pos].to_owned());
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::collections::VecDeque;
    use std::env;
    use std::pin::Pin;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering as AtomicOrdering};
    use std::task::{Context, Poll};
    use std::time::Duration;

    use bytes::Bytes;
    use futures::{Stream, StreamExt};
    use hyper::http::{Extensions, HeaderMap, Method, Uri};
    use s3s::S3ErrorCode;
    use uuid::Uuid;

    struct TestRoot(PathBuf);

    impl Drop for TestRoot {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn listing_tolerates_objects_deleted_while_it_walks() {
        let root = env::temp_dir().join(format!("s3s-fs-list-race-{}", Uuid::new_v4()));
        std::fs::create_dir_all(&root).unwrap();
        let _root = TestRoot(root.clone());
        let fs = FileSystem::new(&root).unwrap();

        // Enough objects that the walk is still running when the deletions start landing.
        let bucket_root = root.join("bucket");
        let dir = bucket_root.join("prefix");
        std::fs::create_dir_all(&dir).unwrap();
        let paths: Vec<PathBuf> = (0..1000)
            .map(|i| {
                let path = dir.join(format!("{i:05}"));
                std::fs::write(&path, b"x").unwrap();
                path
            })
            .collect();

        let deleter = tokio::task::spawn_blocking(move || {
            for path in paths {
                let _ = std::fs::remove_file(path);
            }
        });

        let mut objects = Vec::new();
        let listed = fs.list_objects_recursive(&bucket_root, "", &mut objects).await;
        deleter.await.unwrap();

        assert!(listed.is_ok(), "a delete running alongside the walk failed the listing");
    }

    #[test]
    fn a_prefix_walk_lists_what_filtering_a_full_walk_lists_and_reads_fewer_directories() {
        let root = TestRoot(env::temp_dir().join(format!("s3s-fs-list-prefix-{}", Uuid::new_v4())));
        for key in [
            "a/b/c/1", "a/b/c/2", "a/b/cd/3", "a/bc/4", "a/b.txt", "ab/c/5", "z/6", "top", "a/b/c-7",
        ] {
            let path = root.0.join(key);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, b"x").unwrap();
        }
        let walk = |prefix: &str| {
            let (files, dirs_read) = walk_files(&root.0, prefix, |_| true).unwrap().unwrap();
            let mut keys: Vec<String> = files.into_iter().map(|file| file.key).collect();
            keys.sort();
            (keys, dirs_read)
        };

        let (all, all_dirs) = walk("");
        assert_eq!((all.len(), all_dirs), (9, 9));
        let long = "x".repeat(300) + "/";
        for prefix in [
            "a", "a/", "a/b", "a/b/", "a/b/c", "a/b/c/", "a/b/c/1", "a/b/c/1/", "a/b/cd/", "ab/", "top", "top/", "none/x/",
            "a//b", "/", "./a/", "../", "a/../ab/", "a/./b/", &long,
        ] {
            let expected: Vec<String> = all.iter().filter(|key| key.starts_with(prefix)).cloned().collect();
            assert_eq!(walk(prefix).0, expected, "prefix {prefix:?}");
        }
        assert_eq!(walk("a/b/c/").1, 1);
        assert_eq!(walk("a/b/c").1, 3);
    }

    #[cfg(unix)]
    #[test]
    fn a_prefix_does_not_lead_the_walk_through_a_symbolic_link() {
        let root = TestRoot(env::temp_dir().join(format!("s3s-fs-list-link-{}", Uuid::new_v4())));
        std::fs::create_dir_all(root.0.join("outside")).unwrap();
        std::fs::create_dir_all(root.0.join("bucket")).unwrap();
        std::fs::write(root.0.join("outside/secret"), b"x").unwrap();
        std::os::unix::fs::symlink(root.0.join("outside"), root.0.join("bucket/link")).unwrap();

        let (files, _) = walk_files(&root.0.join("bucket"), "link/", |_| true).unwrap().unwrap();
        assert!(files.is_empty());
    }

    #[tokio::test]
    async fn listing_a_vanished_bucket_root_reports_no_such_bucket() {
        let root = env::temp_dir().join(format!("s3s-fs-list-vanished-{}", Uuid::new_v4()));
        std::fs::create_dir_all(&root).unwrap();
        let _root = TestRoot(root.clone());
        let fs = FileSystem::new(&root).unwrap();
        let bucket_root = root.join("vanished-bucket");

        let mut objects = Vec::new();
        let err = fs
            .list_objects_recursive(&bucket_root, "", &mut objects)
            .await
            .expect_err("a vanished bucket root must not be listed as empty");
        assert_eq!(err.code(), &S3ErrorCode::NoSuchBucket);

        let err = fs
            .list_objects_recursive(&bucket_root, "a/b/", &mut objects)
            .await
            .expect_err("a prefix must not hide that the bucket is gone");
        assert_eq!(err.code(), &S3ErrorCode::NoSuchBucket);

        let mut objects = Vec::new();
        let mut common_prefixes = std::collections::BTreeSet::new();
        let err = fs
            .list_objects_with_delimiter(&bucket_root, "", "/", &mut objects, &mut common_prefixes)
            .await
            .expect_err("a vanished bucket root must not be listed as empty");
        assert_eq!(err.code(), &S3ErrorCode::NoSuchBucket);
    }

    #[tokio::test]
    async fn a_range_body_is_exact_and_arrives_in_large_chunks() {
        let (root, fs) = new_fs("range-body");
        let data: Vec<u8> = (0..3_000_000_u32).flat_map(u32::to_le_bytes).collect();
        std::fs::write(root.0.join("bucket/key"), &data).unwrap();

        for (first, last) in [(0, 0), (4095, 4096), (1_000_001, 3_000_000), (11_999_999, 11_999_999)] {
            let input = GetObjectInput::builder()
                .bucket("bucket".to_owned())
                .key("key".to_owned())
                .range(Some(Range::Int { first, last: Some(last) }))
                .build()
                .unwrap();
            let body = fs.get_object(request(input)).await.unwrap().output.body.unwrap();
            let chunks: Vec<Bytes> = body.map(Result::unwrap).collect().await;
            let (from, to) = (usize::try_from(first).unwrap(), usize::try_from(last).unwrap());
            assert!(chunks.concat() == data[from..=to], "range {first}-{last}");
            // 2,000,000 bytes in pieces of 256 KiB, not the 489 pieces of 4 KiB.
            assert!(chunks.len() <= 8, "range {first}-{last} came in {} chunks", chunks.len());
        }
    }

    fn request<T>(input: T) -> S3Request<T> {
        S3Request {
            input,
            method: Method::PUT,
            uri: Uri::from_static("/"),
            headers: HeaderMap::new(),
            extensions: Extensions::new(),
            credentials: None,
            region: None,
            service: None,
            trailing_headers: None,
        }
    }

    fn new_fs(name: &str) -> (TestRoot, Arc<FileSystem>) {
        let root = env::temp_dir().join(format!("s3s-fs-{name}-{}", Uuid::new_v4()));
        std::fs::create_dir_all(root.join("bucket")).unwrap();
        let fs = Arc::new(FileSystem::new(&root).unwrap());
        (TestRoot(root), fs)
    }

    fn crc64nvme(body: &[u8]) -> Option<String> {
        let mut hasher = s3s::checksum::ChecksumHasher {
            crc64nvme: Some(default()),
            ..Default::default()
        };
        hasher.update(body);
        hasher.finalize().checksum_crc64nvme
    }

    /// A body that sends its first chunk, then holds back its last one until every writer
    /// counted in `arrived` has sent a first chunk. A writer streams its body only after its early
    /// condition check, so once the gate opens every writer has passed that check and they all
    /// reach the publish step together.
    struct GatedBody {
        chunks: VecDeque<Bytes>,
        arrived: Arc<AtomicUsize>,
        writers: usize,
        counted: bool,
    }

    impl Stream for GatedBody {
        type Item = Result<Bytes, io::Error>;

        fn poll_next(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
            let this = self.get_mut();
            if this.chunks.len() == 1 {
                if !this.counted {
                    this.arrived.fetch_add(1, AtomicOrdering::SeqCst);
                    this.counted = true;
                }
                if this.arrived.load(AtomicOrdering::SeqCst) < this.writers {
                    cx.waker().wake_by_ref();
                    return Poll::Pending;
                }
            }
            Poll::Ready(this.chunks.pop_front().map(Ok))
        }
    }

    fn gated_put(key: &str, body: &[u8], arrived: &Arc<AtomicUsize>, writers: usize) -> PutObjectInput {
        let (head, tail) = body.split_at(1);
        let stream = GatedBody {
            chunks: VecDeque::from([Bytes::copy_from_slice(head), Bytes::copy_from_slice(tail)]),
            arrived: Arc::clone(arrived),
            writers,
            counted: false,
        };
        PutObjectInput::builder()
            .bucket("bucket".to_owned())
            .key(key.to_owned())
            .body(Some(StreamingBlob::wrap(stream)))
            .checksum_crc64nvme(crc64nvme(body))
            .content_type(Some(String::from_utf8(body.to_vec()).unwrap()))
            .build()
            .unwrap()
    }

    /// Runs every put at once. A writer that errors before the gate leaves the others waiting at
    /// it for good, so each one is bounded.
    async fn race_puts(fs: &Arc<FileSystem>, inputs: Vec<PutObjectInput>) -> Vec<S3Result<S3Response<PutObjectOutput>>> {
        let tasks: Vec<_> = inputs
            .into_iter()
            .map(|input| {
                let fs = Arc::clone(fs);
                tokio::spawn(async move { fs.put_object(request(input)).await })
            })
            .collect();
        let mut results = Vec::with_capacity(tasks.len());
        for task in tasks {
            let joined = tokio::time::timeout(Duration::from_secs(60), task)
                .await
                .expect("a writer did not finish within 60 s");
            results.push(joined.unwrap());
        }
        results
    }

    /// An object as one read returned it. Every test body is also written as its content type,
    /// so a read pairs correctly only when its body, checksum and attributes all come from one
    /// write.
    struct Stored {
        body: Vec<u8>,
        checksum: Option<String>,
        content_type: Option<String>,
    }

    impl Stored {
        fn is_paired(&self) -> bool {
            self.checksum == crc64nvme(&self.body) && self.content_type.as_deref().map(str::as_bytes) == Some(&self.body[..])
        }
    }

    async fn get(fs: &FileSystem, key: &str) -> Stored {
        let input = GetObjectInput::builder()
            .bucket("bucket".to_owned())
            .key(key.to_owned())
            .build()
            .unwrap();
        let output = fs.get_object(request(input)).await.unwrap().output;
        let mut body = output.body.unwrap();
        let mut bytes = Vec::new();
        while let Some(chunk) = body.next().await {
            bytes.extend_from_slice(&chunk.unwrap());
        }
        Stored {
            body: bytes,
            checksum: output.checksum_crc64nvme,
            content_type: output.content_type,
        }
    }

    /// The single successful writer among `results`, after checking that every other one was
    /// refused with `PreconditionFailed`.
    fn sole_winner(results: &[S3Result<S3Response<PutObjectOutput>>]) -> usize {
        let winners: Vec<usize> = (0..results.len()).filter(|&i| results[i].is_ok()).collect();
        assert_eq!(winners.len(), 1, "exactly one conditional writer may succeed, got {}", winners.len());
        for result in results {
            if let Err(err) = result {
                assert_eq!(err.code(), &S3ErrorCode::PreconditionFailed);
            }
        }
        winners[0]
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 4)]
    async fn concurrent_create_if_absent_has_one_winner() {
        const WRITERS: usize = 16;
        let (_root, fs) = new_fs("create-race");
        let arrived = Arc::new(AtomicUsize::new(0));
        let bodies: Vec<Vec<u8>> = (0..WRITERS).map(|i| format!("writer {i:02} record").into_bytes()).collect();
        let inputs = bodies
            .iter()
            .map(|body| {
                let mut input = gated_put("prov", body, &arrived, WRITERS);
                input.if_none_match = Some(ETagCondition::Any);
                input
            })
            .collect();

        let winner = sole_winner(&race_puts(&fs, inputs).await);

        let stored = get(&fs, "prov").await;
        assert_eq!(stored.body, bodies[winner], "the stored body is the winner's");
        assert!(stored.is_paired(), "the stored checksum and attributes belong to the stored body");
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 4)]
    async fn concurrent_if_match_has_one_winner() {
        const WRITERS: usize = 16;
        let (_root, fs) = new_fs("cas-race");
        let seed = gated_put("record", b"version 0", &Arc::new(AtomicUsize::new(0)), 1);
        let etag = fs.put_object(request(seed)).await.unwrap().output.e_tag.unwrap();
        let arrived = Arc::new(AtomicUsize::new(0));
        let bodies: Vec<Vec<u8>> = (0..WRITERS)
            .map(|i| format!("version 1 from writer {i:02}").into_bytes())
            .collect();
        let inputs = bodies
            .iter()
            .map(|body| {
                let mut input = gated_put("record", body, &arrived, WRITERS);
                input.if_match = Some(ETagCondition::ETag(etag.clone()));
                input
            })
            .collect();

        let winner = sole_winner(&race_puts(&fs, inputs).await);

        let stored = get(&fs, "record").await;
        assert_eq!(stored.body, bodies[winner], "the stored body is the winner's");
        assert!(stored.is_paired(), "the stored checksum and attributes belong to the stored body");
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 4)]
    async fn overwrites_and_reads_pair_each_body_with_its_checksum() {
        const WRITERS: usize = 8;
        const ROUNDS: usize = 40;
        let (_root, fs) = new_fs("overwrite-race");
        let seed = gated_put("object", b"seed", &Arc::new(AtomicUsize::new(0)), 1);
        fs.put_object(request(seed)).await.unwrap();

        let stop = Arc::new(AtomicBool::new(false));
        let readers: Vec<_> = (0..2)
            .map(|_| {
                let fs = Arc::clone(&fs);
                let stop = Arc::clone(&stop);
                tokio::spawn(async move {
                    let (mut total, mut torn) = (0_usize, 0_usize);
                    while !stop.load(AtomicOrdering::SeqCst) {
                        total += 1;
                        if !get(&fs, "object").await.is_paired() {
                            torn += 1;
                        }
                    }
                    (total, torn)
                })
            })
            .collect();

        for round in 0..ROUNDS {
            let arrived = Arc::new(AtomicUsize::new(0));
            let inputs = (0..WRITERS)
                .map(|i| gated_put("object", format!("round {round:02} writer {i:02}").as_bytes(), &arrived, WRITERS))
                .collect();
            for result in race_puts(&fs, inputs).await {
                result.unwrap();
            }
            assert!(
                get(&fs, "object").await.is_paired(),
                "round {round}: the last write's body, checksum and attributes differ"
            );
        }

        stop.store(true, AtomicOrdering::SeqCst);
        for reader in readers {
            let (total, torn) = reader.await.unwrap();
            assert!(total > 0, "a reader never ran");
            assert_eq!(torn, 0, "{torn} of {total} reads paired a body with another write's files");
        }
    }
}
