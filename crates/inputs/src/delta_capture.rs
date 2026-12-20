//! Produce an endpoint original from the checked collection projection.
use super::composition::CompositionEndpoint;
#[cfg(not(verus_keep_ghost))]
use super::{Produced, Store, capture_endpoint, command, output_path, selection, wire};
#[cfg(not(verus_keep_ghost))]
use std::path::Path;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn delta_capture_endpoint(commit: &str, base: &str, candidate: &str)
    -> (endpoint: Option<CompositionEndpoint>)
    ensures endpoint == if commit@ == candidate@ { Some(CompositionEndpoint::Candidate) }
        else if commit@ == base@ { Some(CompositionEndpoint::Base) }
        else { None },
{
    if commit == candidate { Some(CompositionEndpoint::Candidate) }
    else if commit == base { Some(CompositionEndpoint::Base) }
    else { None }
}
}

/// Produce one original for a fixed DELTA with no selected tests.
#[cfg(not(verus_keep_ghost))]
// verus-boundary dcaca316d9651923b6b3dff285d82c132618868305b2fd787938ccfffeb633d2 Forward the detector API to the scoped capture entry without a release directory.
pub fn capture_delta(
    root: &Path,
    config: &str,
    base: &str,
    candidate: &str,
    commit: &str,
    output: &str,
) -> Result<Produced, String> {
    capture_selected_delta(
        root,
        config,
        base,
        candidate,
        commit,
        output,
        selection::DeltaScope::Detector,
        None,
    )
}

/// Capture the registered projection for a detector or a native collection job.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn capture_selected_delta(
    root: &Path,
    config: &str,
    base: &str,
    candidate: &str,
    commit: &str,
    output: &str,
    scope: selection::DeltaScope<'_>,
    release: Option<&Path>,
) -> Result<Produced, String> {
    use selection::EndpointView::CheckedOut;

    let endpoint = delta_capture_endpoint(commit, base, candidate)
        .ok_or("E_INPUT_SCOPE: capture commit is outside the fixed DELTA")?;
    wire::full_oid(base.as_bytes())?;
    wire::full_oid(candidate.as_bytes())?;
    let root = &Store::open(root)?;
    output_path(root, output)?;
    let mut views = selection::REGISTRY_VIEWS;
    match endpoint {
        CompositionEndpoint::Base => views[0] = CheckedOut(endpoint),
        CompositionEndpoint::Candidate => views[1] = CheckedOut(endpoint),
    }
    let endpoints = selection::endpoints(root, config, base, candidate, views)?;
    let effective = endpoints[1].effective_config()?;
    let profile = selection::input_profile(root, effective, true)?;
    if profile.has_execution_units != Some(true) {
        return Err("E_INPUT_SCOPE: capture-delta requires registered execution units".into());
    }
    let projection = selection::registered_collection_inputs(
        root, config, base, candidate, &endpoints, &profile, scope,
    )?;
    let (endpoint, required) = match endpoint {
        CompositionEndpoint::Base => (&endpoints[0], &projection.base),
        CompositionEndpoint::Candidate => (&endpoints[1], &projection.candidate),
    };
    capture_endpoint(
        root,
        config,
        commit,
        output,
        endpoint,
        selection::CaptureScope::Required(required),
        release,
        |spec, input| command::run(root, spec, input),
    )
}
