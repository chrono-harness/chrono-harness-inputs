//! Produce an endpoint original from the checked collection projection.
use super::composition::CompositionEndpoint;
use super::selection::EndpointView;
#[cfg(not(verus_keep_ghost))]
use super::{Produced, Store, capture_endpoint, command, output_path, selection, wire};
#[cfg(not(verus_keep_ghost))]
use std::path::Path;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) fn endpoint_index(endpoint: CompositionEndpoint) -> (index: usize)
    ensures index == if endpoint is Base { 0usize } else { 1usize },
{
    match endpoint { CompositionEndpoint::Base => 0, CompositionEndpoint::Candidate => 1 }
}

pub fn checkout_views(endpoint: CompositionEndpoint) -> (views: [EndpointView; 2])
    ensures match endpoint {
        CompositionEndpoint::Base =>
            views@[0] == EndpointView::CheckedOut(CompositionEndpoint::Base)
            && views@[1] == EndpointView::Registry(CompositionEndpoint::Candidate),
        CompositionEndpoint::Candidate =>
            views@[0] == EndpointView::Registry(CompositionEndpoint::Base)
            && views@[1] == EndpointView::CheckedOut(CompositionEndpoint::Candidate),
    },
{
    let mut views = super::selection::REGISTRY_VIEWS;
    views[endpoint_index(endpoint)] = EndpointView::CheckedOut(endpoint);
    views
}

pub fn required_inputs<'a, T, U>(
    endpoint: CompositionEndpoint, documents: &'a [T; 2], base: &'a U, candidate: &'a U,
) -> (pair: (&'a T, &'a U))
    ensures pair == if endpoint is Base { (&documents@[0], base) }
        else { (&documents@[1], candidate) },
{
    let index = endpoint_index(endpoint);
    (&documents[index], [base, candidate][index])
}

pub(crate) fn require_units(registered: Option<bool>) -> (out: Result<(), String>)
    ensures out.is_ok() == (registered == Some(true)),
        out matches Err(e) ==> e@ == "E_INPUT_SCOPE: capture-delta requires registered execution units"@,
{
    if matches!(registered, Some(true)) { Ok(()) }
    else { Err("E_INPUT_SCOPE: capture-delta requires registered execution units".to_string()) }
}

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
// verus-boundary 14fb3e0142cbf9d8703d0a9bc40c4062f2a41ada3029e2bf6e0a0291fbe8d2ce Forward the detector API to the scoped capture entry without a release directory.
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
        None,
    )
}

/// Capture the registered projection for a detector or a native collection job.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 56378ab11c8c098e3d9d2b25d8930e2421ca2658bd9f29b465199ed4d6d58ea8 Query fixed documents and registration using the verified checkout index and unit admission.
pub(crate) fn capture_selected_delta(
    root: &Path,
    config: &str,
    base: &str,
    candidate: &str,
    commit: &str,
    output: &str,
    scope: selection::DeltaScope<'_>,
    release: Option<&Path>,
    candidate_root: Option<&Path>,
) -> Result<Produced, String> {
    let endpoint = delta_capture_endpoint(commit, base, candidate)
        .ok_or("E_INPUT_SCOPE: capture commit is outside the fixed DELTA")?;
    wire::full_oid(base.as_bytes())?;
    wire::full_oid(candidate.as_bytes())?;
    let root = &Store::open(root)?;
    output_path(root, output)?;
    let endpoints = if let Some(active) = candidate_root {
        selection::baseline_endpoints(root, active, config, base, candidate)?
    } else {
        selection::endpoints(root, config, base, candidate, checkout_views(endpoint))?
    };
    let active = candidate_root.unwrap_or(root);
    let effective = endpoints[1].effective_config()?;
    let profile = selection::input_profile(active, effective, true)?;
    require_units(profile.has_execution_units)?;
    let projection = selection::registered_collection_inputs(
        active, config, base, candidate, &endpoints, &profile, scope,
    )?;
    let (endpoint, required) = required_inputs(
        endpoint,
        &endpoints,
        &projection.base,
        &projection.candidate,
    );
    capture_endpoint(
        root,
        config,
        commit,
        output,
        endpoint,
        selection::CaptureScope::Required(required),
        release,
        candidate_root.map(|_| (base, candidate, commit)),
        |spec, input| command::run(root, spec, input),
    )
}
