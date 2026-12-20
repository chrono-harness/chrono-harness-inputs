#[cfg(not(verus_keep_ghost))]
mod native {
    pub use crate::artifacts::exchange;
    pub use crate::files::clone_unavailable;
    thread_local! {
        pub static RESERVE_ERROR: std::cell::Cell<Option<std::io::Error>> = const { std::cell::Cell::new(None) };
        pub static NO_CLONE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }
    pub use crate::files::{SdkAlias, canonical, copy_hashed, observe_file, sha256};
    pub use crate::selection::{
        CaptureScope, DeltaScope, Endpoint, capture_plan, capture_plan_from, collection_inputs,
        resolve_reservations, selected_tests,
    };
    pub use crate::snapshot::snapshot_shape;

    pub fn store_with_policy(
        root: &std::path::Path,
        input: &std::path::Path,
        reply: fn(&std::path::Path, serde_json::Value) -> Result<serde_json::Value, String>,
    ) -> Result<serde_json::Value, String> {
        let mut store = crate::Store::open(root)?;
        store.responder = Some(reply);
        let stored = crate::store(&store, input)?;
        store.release_stage()?;
        Ok(stored)
    }

    pub fn retention_round_trip(
        root: &std::path::Path,
        reply: fn(&std::path::Path, serde_json::Value) -> Result<serde_json::Value, String>,
        bytes: &[u8],
    ) -> Result<(bool, bool), String> {
        let mut store = crate::Store::open(root)?;
        store.responder = Some(reply);
        let accepted = store.accepts("snapshot")?;
        store.retain("original")?;
        store.dependencies("snapshot", &["original".into()])?;
        let published = store.publish_text("snapshot", bytes, serde_json::Value::Null)?;
        Ok((accepted, published))
    }

    pub fn with_local_stage(
        root: &std::path::Path,
        length: u64,
        write: impl FnOnce(&mut dyn std::io::Write) -> Result<(String, u64), String>,
    ) -> Result<(), String> {
        let store = crate::Store::open(root)?;
        crate::custody::StagedBlob::write(&store, length, |file| write(file))?;
        store.release_stage()
    }

    pub fn transfer_stages(
        root: &std::path::Path,
        reply: fn(&std::path::Path, serde_json::Value) -> Result<serde_json::Value, String>,
    ) -> Result<(), String> {
        let mut store = crate::Store::open(root)?;
        store.responder = Some(reply);
        for key in ["a", "b"] {
            let (stage, digest, size) = crate::custody::StagedBlob::copy_original(
                &store,
                3,
                &serde_json::Value::Null,
                key,
                None,
            )?;
            crate::publish_blob(&store, &stage.path, digest, size)?;
        }
        store.release_stage()
    }

    pub fn capture_with_plan(
        root: &std::path::Path,
        config: &str,
        commit: &str,
        output: &str,
        endpoint: &Endpoint,
        scope: CaptureScope<'_>,
        invoke: impl FnMut(
            &crate::command::CommandSpec,
            &[u8],
        ) -> Result<(i32, Vec<u8>, Vec<u8>), String>,
    ) -> Result<crate::Produced, String> {
        let root = crate::Store::open(root)?;
        crate::capture_endpoint(&root, config, commit, output, endpoint, scope, None, invoke)
    }
}
#[cfg(not(verus_keep_ghost))]
pub use native::*;

#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, vpanic as panic};

#[cfg(verus_keep_ghost)]
verus! {
fn local_store_skips_the_producer_and_adoption_propagates_its_reply(error: String) {
    use super::policy::retention_request;
    let forbidden = || -> (r: Result<bool, String>) requires false, { Ok(true) };
    let local = retention_request(false, false, forbidden);
    assert(local == Ok::<bool, String>(false));
    let accept = || -> (r: Result<bool, String>) ensures r == Ok::<bool, String>(true), { Ok(true) };
    let accepted = retention_request(true, false, accept);
    assert(accepted == Ok::<bool, String>(true));
    let fail = || -> (r: Result<(), String>) ensures r == Err::<(), String>(error), { Err(error) };
    let rejected = retention_request(true, (), fail);
    assert(rejected == Err::<(), String>(error));
}

fn staging_recovery_rejects_unproven_identity(dev: u64, inode: u64, changed: u64)
    requires inode != changed,
{
    use super::policy::{owned_marker, same_stage, stage_expired, stage_suffix};
    let held = (dev, inode);
    if !same_stage(held, held, true, true)
        || same_stage(held, (dev, changed), true, true)
        || same_stage(held, held, false, true)
        || same_stage(held, held, true, false)
        || owned_marker(None)
        || owned_marker(Some((false, 1, 0)))
        || owned_marker(Some((true, 2, 0)))
        || owned_marker(Some((true, 1, 1)))
        || !owned_marker(Some((true, 1, 0)))
        || stage_expired(None) || stage_expired(Some(86399)) || !stage_expired(Some(86400))
        || stage_suffix(&[48u8; 15]) { panic!(); }
    let invalid = [47u8; 16];
    let rejected = stage_suffix(&invalid);
    assert(invalid@[0] == 47);
    assert(!rejected);
    let valid = [90u8; 16];
    let accepted = stage_suffix(&valid);
    assert forall|i: int| 0 <= i < 16 implies #[trigger] valid@[i] == 90 by { }
    assert(accepted);
}

fn reservation_boundaries() {
    use super::policy::reservation_size;
    if !matches!(reservation_size(0), Ok(None))
        || !matches!(reservation_size(1), Ok(Some(1)))
        || !matches!(reservation_size(9223372036854775807), Ok(Some(i64::MAX)))
        || !matches!(reservation_size(9223372036854775808), Err(_))
        || !matches!(reservation_size(u64::MAX), Err(_)) { panic!(); }
}
}
