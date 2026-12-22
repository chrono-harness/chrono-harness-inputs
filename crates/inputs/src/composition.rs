//! Offline composition of explicitly addressed original endpoint captures.
#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::files::sha256;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

verus! {
#[derive(Clone, Copy)]
pub enum CompositionEndpoint { Base, Candidate }

impl CompositionEndpoint {
    pub fn name(self) -> (name: &'static str)
        ensures name@ == match self { Self::Base => "base"@, Self::Candidate => "candidate"@ },
    {
        match self { Self::Base => "base", Self::Candidate => "candidate" }
    }
}

#[derive(Clone, Copy)]
pub enum SelectedInputCoverage<'a> {
    Unresolved,
    Missing(&'a str),
    Complete,
}

pub enum CoverageGap<'a> {
    Original,
    Selection,
    Input(&'a str),
}

pub fn selected_input_coverage<'a>(rows: Option<&[(&'a str, bool)]>)
    -> (out: SelectedInputCoverage<'a>)
    ensures match rows {
        None => out == SelectedInputCoverage::Unresolved,
        Some(rows) => match out {
            SelectedInputCoverage::Missing(key) =>
                exists|i: int| 0 <= i < rows.len() && #[trigger] rows@[i] == (key, false)
                    && forall|j: int| 0 <= j < i ==> (#[trigger] rows@[j]).1,
            SelectedInputCoverage::Complete => forall|i: int| 0 <= i < rows.len() ==> (#[trigger] rows@[i]).1,
            _ => false,
        },
    },
{
    let Some(rows) = rows else { return SelectedInputCoverage::Unresolved; };
    match super::first_unsatisfied(rows) {
        Some(key) => SelectedInputCoverage::Missing(key),
        None => SelectedInputCoverage::Complete,
    }
}

pub open spec fn endpoint_gap<'a>(present: bool, inputs: SelectedInputCoverage<'a>) -> Option<CoverageGap<'a>> {
    if !present { Some(CoverageGap::Original) }
    else {
        match inputs {
            SelectedInputCoverage::Unresolved => Some(CoverageGap::Selection),
            SelectedInputCoverage::Missing(key) => Some(CoverageGap::Input(key)),
            SelectedInputCoverage::Complete => None,
        }
    }
}

fn endpoint_gap_observed<'a>(present: bool, inputs: SelectedInputCoverage<'a>) -> (out: Option<CoverageGap<'a>>)
    ensures out == endpoint_gap(present, inputs),
{
    if !present { Some(CoverageGap::Original) }
    else {
        match inputs {
            SelectedInputCoverage::Unresolved => Some(CoverageGap::Selection),
            SelectedInputCoverage::Missing(key) => Some(CoverageGap::Input(key)),
            SelectedInputCoverage::Complete => None,
        }
    }
}

/// Publication requires base coverage before inspecting the candidate result.
pub fn require_composition_coverage<'a>(
    base_present: bool, base: SelectedInputCoverage<'a>,
    candidate_present: bool, candidate: SelectedInputCoverage<'a>,
) -> (out: Result<(), (CompositionEndpoint, CoverageGap<'a>)>)
    ensures out == match endpoint_gap(base_present, base) {
        Some(gap) => Err((CompositionEndpoint::Base, gap)),
        None => match endpoint_gap(candidate_present, candidate) {
            Some(gap) => Err((CompositionEndpoint::Candidate, gap)),
            None => Ok(()),
        },
    },
{
    if let Some(gap) = endpoint_gap_observed(base_present, base) {
        return Err((CompositionEndpoint::Base, gap));
    }
    match endpoint_gap_observed(candidate_present, candidate) {
        Some(gap) => Err((CompositionEndpoint::Candidate, gap)),
        None => Ok(()),
    }
}

/// 仅观察原声明数组与 ID 字段；匹配由本证明根完成。
pub trait CompositionInputRows {
    spec fn count(&self) -> nat;
    spec fn id_at(&self, index: int) -> Option<&str>;

    fn len(&self) -> (out: usize)
        ensures out == self.count();

    fn id(&self, index: usize) -> (out: Option<&str>)
        requires index < self.count(),
        ensures out == self.id_at(index as int);
}

pub open spec fn composition_input_matches<R: CompositionInputRows>(
    rows: &R, index: int, expected: Seq<char>) -> bool
{
    match rows.id_at(index) { Some(id) => id@ == expected, None => false }
}

pub open spec fn first_composition_input<R: CompositionInputRows>(
    rows: &R, expected: Seq<char>, out: Option<usize>) -> bool
{
    match out {
        Some(index) => index < rows.count() && composition_input_matches(rows, index as int, expected)
            && forall|j: int| 0 <= j < index ==> !composition_input_matches(rows, j, expected),
        None => forall|j: int| 0 <= j < rows.count() ==> !composition_input_matches(rows, j, expected),
    }
}

pub fn find_composition_input<R: CompositionInputRows>(rows: &R, expected: &str)
    -> (out: Option<usize>)
    ensures first_composition_input(rows, expected@, out),
{
    let count = rows.len();
    let mut index = 0usize;
    while index < count
        invariant index <= count, count == rows.count(),
            forall|j: int| 0 <= j < index ==> !composition_input_matches(rows, j, expected@),
        decreases count - index,
    {
        if let Some(id) = rows.id(index) {
            if id == expected { return Some(index); }
        }
        assert(!composition_input_matches(rows, index as int, expected@));
        index += 1;
    }
    None
}

pub enum CompositionImportError<'a> {
    Unregistered(&'a str),
    Blob(String),
    Admission(&'a str, String),
}

pub open spec fn composition_import_error_parts(error: CompositionImportError, endpoint: Seq<char>,
    parts: [&str; 6]) -> bool
{
    parts@[0]@ == "E_COMPOSE_INPUT: "@ && parts@[1]@ == endpoint && match error {
        CompositionImportError::Unregistered(id) => parts@[2]@ == " unregistered "@
            && parts@[3]@ == id@ && parts@[4]@ == ""@ && parts@[5]@ == ""@,
        CompositionImportError::Blob(_) => false,
        CompositionImportError::Admission(id, error) => parts@[2]@ == " "@
            && parts@[3]@ == error@ && parts@[4]@ == " "@ && parts@[5]@ == id@,
    }
}

impl<'a> CompositionImportError<'a> {
    pub fn render<F>(self, endpoint: &str, render: &F) -> (out: String)
        where F: Fn([&str; 6]) -> String,
        requires forall|parts: [&str; 6]| composition_import_error_parts(self, endpoint@, parts)
            ==> #[trigger] render.requires((parts,)),
        ensures match self {
            Self::Blob(error) => out == error,
            _ => exists|parts: [&str; 6]| composition_import_error_parts(self, endpoint@, parts)
                && #[trigger] render.ensures((parts,), out),
        },
    {
        let ghost initial = self;
        match self {
            Self::Unregistered(id) => {
                let parts = ["E_COMPOSE_INPUT: ", endpoint, " unregistered ", id, "", ""];
                assert(composition_import_error_parts(initial, endpoint@, parts));
                render(parts)
            },
            Self::Blob(error) => error,
            Self::Admission(id, error) => {
                let detail = error.as_str();
                let parts = ["E_COMPOSE_INPUT: ", endpoint, " ", detail, " ", id];
                assert(composition_import_error_parts(initial, endpoint@, parts));
                render(parts)
            },
        }
    }
}

#[verifier::opaque]
#[verifier::prophetic]
pub open spec fn composition_import_file_result<'a, S, V: 'a, D, O, L, I, A, W>(
    initial: S, id: &'a str, value: &'a V, lookup: &L, import: &I, admit: &A, write: &W,
    out: (S, Result<(), CompositionImportError<'a>>)) -> bool
    where L: Fn(S, &'a str) -> (S, Option<D>),
        I: Fn(S, &'a V) -> (S, Result<O, String>),
        A: Fn(S, D, &O) -> (S, Result<(), String>),
        W: Fn(S, &'a str, O) -> S,
{
    exists|located: S, declaration: Option<D>|
        #[trigger] lookup.ensures((initial, id), (located, declaration))
        && match declaration {
            None => out.0 == located
                && out.1 == Err::<(), CompositionImportError<'a>>(CompositionImportError::Unregistered(id)),
            Some(declared) => exists|loaded: S, importing: Result<O, String>|
                #[trigger] import.ensures((located, value), (loaded, importing))
                && match importing {
                    Err(error) => out.0 == loaded
                        && out.1 == Err::<(), CompositionImportError<'a>>(CompositionImportError::Blob(error)),
                    Ok(observed) => exists|admitted: S, decision: Result<(), String>|
                        #[trigger] admit.ensures((loaded, declared, &observed), (admitted, decision))
                        && match decision {
                            Err(error) => out.0 == admitted
                                && out.1 == Err::<(), CompositionImportError<'a>>(
                                    CompositionImportError::Admission(id, error)),
                            Ok(()) => out.1 == Ok::<(), CompositionImportError<'a>>(())
                                && write.ensures((admitted, id, observed), out.0),
                        },
                },
        }
}

/// 查声明、导入、准入后才写入；每个失败保留该阶段状态与原错误。
pub fn import_composition_file<'a, S, V: 'a, D, O, L, I, A, W>(
    initial: S, id: &'a str, value: &'a V, lookup: &L, import: &I, admit: &A, write: &W,
) -> (out: (S, Result<(), CompositionImportError<'a>>))
    where L: Fn(S, &'a str) -> (S, Option<D>),
        I: Fn(S, &'a V) -> (S, Result<O, String>),
        A: Fn(S, D, &O) -> (S, Result<(), String>),
        W: Fn(S, &'a str, O) -> S,
    requires forall|state: S, id: &'a str| lookup.requires((state, id)),
        forall|state: S, value: &'a V| import.requires((state, value)),
        forall|state: S, declared: D, observed: &O| admit.requires((state, declared, observed)),
        forall|state: S, id: &'a str, observed: O| write.requires((state, id, observed)),
    ensures composition_import_file_result(initial, id, value, lookup, import, admit, write, out),
{
    reveal(composition_import_file_result);
    let ghost start = initial;
    let (state, declaration) = lookup(initial, id);
    let ghost located = state;
    let ghost locating = declaration;
    assert(lookup.ensures((start, id), (located, locating)));
    let declared = match declaration {
        None => return (state, Err(CompositionImportError::Unregistered(id))),
        Some(declared) => declared,
    };
    let (state, importing) = import(state, value);
    let ghost loaded = state;
    let ghost loading = importing;
    assert(import.ensures((located, value), (loaded, loading)));
    let observed = match importing {
        Err(error) => return (state, Err(CompositionImportError::Blob(error))),
        Ok(observed) => observed,
    };
    let ghost observation = observed;
    let (state, decision) = admit(state, declared, &observed);
    let ghost admitted = state;
    let ghost admitting = decision;
    assert(admit.ensures((loaded, declared, &observation), (admitted, admitting)));
    match decision {
        Err(error) => (state, Err(CompositionImportError::Admission(id, error))),
        Ok(()) => {
            let next = write(state, id, observed);
            assert(write.ensures((admitted, id, observation), next));
            (next, Ok(()))
        },
    }
}

#[verifier::prophetic]
pub open spec fn composition_import_files_prefix<'a, S, V: 'a, D, O, L, I, A, W>(
    initial: S, rows: Seq<(&'a str, &'a V)>, states: Seq<S>,
    lookup: &L, import: &I, admit: &A, write: &W) -> bool
    where L: Fn(S, &'a str) -> (S, Option<D>),
        I: Fn(S, &'a V) -> (S, Result<O, String>),
        A: Fn(S, D, &O) -> (S, Result<(), String>),
        W: Fn(S, &'a str, O) -> S,
{
    0 < states.len() <= rows.len() + 1 && states[0] == initial
        && forall|i: int| 0 <= i < states.len() - 1 ==>
            #[trigger] composition_import_file_result(states[i], rows[i].0, rows[i].1,
                lookup, import, admit, write, (states[i + 1], Ok::<(), CompositionImportError<'a>>(())))
}

/// 保留原文件顺序及成功前缀；首错后不再处理或写入后续项。
pub fn import_composition_files<'a, S, V: 'a, D, O, L, I, A, W>(
    initial: S, rows: &[(&'a str, &'a V)], lookup: &L, import: &I, admit: &A, write: &W,
) -> (out: (S, Result<(), CompositionImportError<'a>>))
    where L: Fn(S, &'a str) -> (S, Option<D>),
        I: Fn(S, &'a V) -> (S, Result<O, String>),
        A: Fn(S, D, &O) -> (S, Result<(), String>),
        W: Fn(S, &'a str, O) -> S,
    requires forall|state: S, id: &'a str| lookup.requires((state, id)),
        forall|state: S, value: &'a V| import.requires((state, value)),
        forall|state: S, declared: D, observed: &O| admit.requires((state, declared, observed)),
        forall|state: S, id: &'a str, observed: O| write.requires((state, id, observed)),
    ensures exists|states: Seq<S>|
        #[trigger] composition_import_files_prefix(initial, rows@, states, lookup, import, admit, write)
        && match out.1 {
            Ok(()) => states.len() == rows.len() + 1 && out.0 == states.last(),
            Err(error) => states.len() <= rows.len()
                && composition_import_file_result(states.last(), rows@[states.len() - 1].0,
                    rows@[states.len() - 1].1, lookup, import, admit, write,
                    (out.0, Err::<(), CompositionImportError<'a>>(error))),
        },
{
    let ghost start = initial;
    let mut current = initial;
    let ghost states = seq![start];
    let mut i = 0usize;
    while i < rows.len()
        invariant start == initial, i <= rows.len(), states.len() == i + 1,
            states.last() == current,
            composition_import_files_prefix(start, rows@, states, lookup, import, admit, write),
            forall|state: S, id: &'a str| lookup.requires((state, id)),
            forall|state: S, value: &'a V| import.requires((state, value)),
            forall|state: S, declared: D, observed: &O| admit.requires((state, declared, observed)),
            forall|state: S, id: &'a str, observed: O| write.requires((state, id, observed)),
        decreases rows.len() - i,
    {
        let ghost before = current;
        let (id, value) = rows[i];
        let (next, result) = import_composition_file(current, id, value, lookup, import, admit, write);
        let ghost outcome = result;
        assert(composition_import_file_result(before, id, value, lookup, import, admit, write,
            (next, outcome)));
        match result {
            Err(error) => {
                let out = (next, Err(error));
                assert(states.len() <= rows.len());
                assert(composition_import_files_prefix(initial, rows@, states, lookup, import, admit, write));
                assert(composition_import_file_result(states.last(), rows@[states.len() - 1].0,
                    rows@[states.len() - 1].1, lookup, import, admit, write,
                    (out.0, Err::<(), CompositionImportError<'a>>(error))));
                return out;
            },
            Ok(unit) => {
                assert(unit == ());
                assert(outcome == Ok::<(), CompositionImportError<'a>>(()));
                assert(before == states.last());
                proof {
                    let previous = states;
                    states = states.push(next);
                    assert forall|j: int| 0 <= j < states.len() - 1 implies
                        #[trigger] composition_import_file_result(states[j], rows@[j].0, rows@[j].1,
                            lookup, import, admit, write,
                            (states[j + 1], Ok::<(), CompositionImportError<'a>>(()))) by {
                        if j < previous.len() - 1 {
                            assert(composition_import_file_result(previous[j], rows@[j].0, rows@[j].1,
                                lookup, import, admit, write,
                                (previous[j + 1], Ok::<(), CompositionImportError<'a>>(()))));
                        }
                    }
                }
                current = next;
            },
        }
        i += 1;
    }
    (current, Ok(()))
}

pub enum CompositionMergeError<'a> {
    Environment(CompositionEndpoint),
    Files(String),
    Conflict(CompositionEndpoint, &'a str),
}

#[verifier::prophetic]
pub open spec fn composition_merge_files_prefix<'a, S, V: 'a, P, W>(
    initial: S, endpoint: CompositionEndpoint, rows: Seq<(&'a str, &'a V)>,
    states: Seq<S>, prior: &P, write: &W) -> bool
    where P: Fn(&S, CompositionEndpoint, &'a str, &'a V) -> Option<bool>,
        W: Fn(S, CompositionEndpoint, &'a str, &'a V) -> S,
{
    0 < states.len() <= rows.len() + 1 && states[0] == initial
        && forall|i: int| 0 <= i < states.len() - 1 ==>
            (exists|same: Option<bool>|
                #[trigger] prior.ensures((&states[i], endpoint, rows[i].0, rows[i].1), same)
                && same != Some(false))
            && #[trigger] write.ensures((states[i], endpoint, rows[i].0, rows[i].1), states[i + 1])
}

#[verifier::prophetic]
pub open spec fn composition_merge_files_result<'a, S, V: 'a, P, W>(
    initial: S, endpoint: CompositionEndpoint, rows: Seq<(&'a str, &'a V)>,
    prior: &P, write: &W, out: (S, Result<(), CompositionMergeError<'a>>)) -> bool
    where P: Fn(&S, CompositionEndpoint, &'a str, &'a V) -> Option<bool>,
        W: Fn(S, CompositionEndpoint, &'a str, &'a V) -> S,
{
    exists|states: Seq<S>|
        #[trigger] composition_merge_files_prefix(initial, endpoint, rows, states, prior, write)
        && out.0 == states.last() && match out.1 {
            Ok(()) => states.len() == rows.len() + 1,
            Err(error) => states.len() <= rows.len()
                && error == CompositionMergeError::Conflict(endpoint, rows[states.len() - 1].0)
                && prior.ensures((&states.last(), endpoint, rows[states.len() - 1].0,
                    rows[states.len() - 1].1), Some(false)),
        }
}

/// Merge in original map order, preserving successful writes and stopping before the first conflict.
pub fn merge_composition_files<'a, S, V: 'a, P, W>(
    initial: S, endpoint: CompositionEndpoint, rows: &[(&'a str, &'a V)],
    prior: &P, write: &W) -> (out: (S, Result<(), CompositionMergeError<'a>>))
    where P: Fn(&S, CompositionEndpoint, &'a str, &'a V) -> Option<bool>,
        W: Fn(S, CompositionEndpoint, &'a str, &'a V) -> S,
    requires forall|state: &S, endpoint: CompositionEndpoint, id: &'a str, value: &'a V|
            prior.requires((state, endpoint, id, value)),
        forall|state: S, endpoint: CompositionEndpoint, id: &'a str, value: &'a V|
            write.requires((state, endpoint, id, value)),
    ensures composition_merge_files_result(initial, endpoint, rows@, prior, write, out),
{
    let mut state = initial;
    let ghost states = seq![initial];
    let mut i = 0usize;
    while i < rows.len()
        invariant i <= rows.len(), states.len() == i + 1, states.last() == state,
            composition_merge_files_prefix(initial, endpoint, rows@, states, prior, write),
            forall|state: &S, endpoint: CompositionEndpoint, id: &'a str, value: &'a V|
                prior.requires((state, endpoint, id, value)),
            forall|state: S, endpoint: CompositionEndpoint, id: &'a str, value: &'a V|
                write.requires((state, endpoint, id, value)),
        decreases rows.len() - i,
    {
        let (id, value) = rows[i];
        let same = prior(&state, endpoint, id, value);
        assert(prior.ensures((&state, endpoint, id, value), same));
        if same == Some(false) {
            let out = (state, Err(CompositionMergeError::Conflict(endpoint, id)));
            assert(composition_merge_files_result(initial, endpoint, rows@, prior, write, out));
            return out;
        }
        let ghost before = state;
        assert(before == states.last());
        let next = write(state, endpoint, id, value);
        assert(write.ensures((before, endpoint, id, value), next));
        proof {
            let previous = states;
            states = states.push(next);
            assert forall|j: int| 0 <= j < states.len() - 1 implies
                (exists|same: Option<bool>|
                    #[trigger] prior.ensures((&states[j], endpoint, rows@[j].0, rows@[j].1), same)
                    && same != Some(false))
                && #[trigger] write.ensures((states[j], endpoint, rows@[j].0, rows@[j].1), states[j + 1]) by {
                if j < previous.len() - 1 {
                    assert(write.ensures((previous[j], endpoint, rows@[j].0, rows@[j].1), previous[j + 1]));
                    assert(exists|same: Option<bool>|
                        #[trigger] prior.ensures((&previous[j], endpoint, rows@[j].0, rows@[j].1), same)
                        && same != Some(false));
                } else {
                    assert(j == i);
                    assert(before == previous[j]);
                    assert(prior.ensures((&before, endpoint, rows@[j].0, rows@[j].1), same));
                }
            }
            assert(composition_merge_files_prefix(initial, endpoint, rows@, states, prior, write));
        }
        state = next;
        i += 1;
    }
    (state, Ok(()))
}

#[verifier::prophetic]
pub open spec fn composition_merge_initialization<'a, S, T, P, I>(
    initial: S, endpoint: CompositionEndpoint, snapshot: &'a T,
    present: &P, initialize: &I, out: S) -> bool
    where P: Fn(&S, CompositionEndpoint) -> bool,
        I: Fn(S, CompositionEndpoint, &'a T) -> S,
{
    exists|already: bool| #[trigger] present.ensures((&initial, endpoint), already)
        && if already { out == initial }
            else { initialize.ensures((initial, endpoint, snapshot), out) }
}

#[verifier::opaque]
#[verifier::prophetic]
pub open spec fn composition_merge_endpoint_result<'a, S, T, V: 'a, P, I, E, F, R, W>(
    initial: S, endpoint: CompositionEndpoint, snapshot: Option<&'a T>,
    present: &P, initialize: &I, environment: &E, files: &F, prior: &R, write: &W,
    out: (S, Result<(), CompositionMergeError<'a>>)) -> bool
    where P: Fn(&S, CompositionEndpoint) -> bool,
        I: Fn(S, CompositionEndpoint, &'a T) -> S,
        E: Fn(&S, CompositionEndpoint, &'a T) -> bool,
        F: Fn(&'a T) -> Result<Vec<(&'a str, &'a V)>, String>,
        R: Fn(&S, CompositionEndpoint, &'a str, &'a V) -> Option<bool>,
        W: Fn(S, CompositionEndpoint, &'a str, &'a V) -> S,
{
    match snapshot {
        None => out.0 == initial && out.1 == Ok::<(), CompositionMergeError<'a>>(()),
        Some(snapshot) => exists|initialized: S|
            #[trigger] composition_merge_initialization(initial, endpoint, snapshot, present, initialize, initialized)
            && exists|same: bool|
                #[trigger] environment.ensures((&initialized, endpoint, snapshot), same)
                && if !same {
                    out.0 == initialized && out.1 == Err::<(), CompositionMergeError<'a>>(
                        CompositionMergeError::Environment(endpoint))
                } else { exists|rows: Result<Vec<(&'a str, &'a V)>, String>|
                    #[trigger] files.ensures((snapshot,), rows) && match rows {
                        Err(error) => out.0 == initialized && out.1 == Err::<(), CompositionMergeError<'a>>(
                            CompositionMergeError::Files(error)),
                        Ok(rows) => composition_merge_files_result(initialized, endpoint, rows@, prior, write, out),
                    }
                },
    }
}

/// Missing endpoints are skipped; initialize before environment admission and file iteration.
pub fn merge_composition_endpoint<'a, S, T, V: 'a, P, I, E, F, R, W>(
    initial: S, endpoint: CompositionEndpoint, snapshot: Option<&'a T>,
    present: &P, initialize: &I, environment: &E, files: &F, prior: &R, write: &W)
    -> (out: (S, Result<(), CompositionMergeError<'a>>))
    where P: Fn(&S, CompositionEndpoint) -> bool,
        I: Fn(S, CompositionEndpoint, &'a T) -> S,
        E: Fn(&S, CompositionEndpoint, &'a T) -> bool,
        F: Fn(&'a T) -> Result<Vec<(&'a str, &'a V)>, String>,
        R: Fn(&S, CompositionEndpoint, &'a str, &'a V) -> Option<bool>,
        W: Fn(S, CompositionEndpoint, &'a str, &'a V) -> S,
    requires forall|state: &S, endpoint: CompositionEndpoint| present.requires((state, endpoint)),
        forall|state: S, endpoint: CompositionEndpoint, snapshot: &'a T|
            initialize.requires((state, endpoint, snapshot)),
        forall|state: &S, endpoint: CompositionEndpoint, snapshot: &'a T|
            environment.requires((state, endpoint, snapshot)),
        forall|snapshot: &'a T| files.requires((snapshot,)),
        forall|state: &S, endpoint: CompositionEndpoint, id: &'a str, value: &'a V|
            prior.requires((state, endpoint, id, value)),
        forall|state: S, endpoint: CompositionEndpoint, id: &'a str, value: &'a V|
            write.requires((state, endpoint, id, value)),
    ensures composition_merge_endpoint_result(initial, endpoint, snapshot,
        present, initialize, environment, files, prior, write, out),
{
    reveal(composition_merge_endpoint_result);
    let snapshot = match snapshot {
        None => return (initial, Ok(())),
        Some(snapshot) => snapshot,
    };
    let already = present(&initial, endpoint);
    assert(present.ensures((&initial, endpoint), already));
    let state = if already { initial } else { initialize(initial, endpoint, snapshot) };
    assert(already || initialize.ensures((initial, endpoint, snapshot), state));
    assert(composition_merge_initialization(initial, endpoint, snapshot, present, initialize, state));
    let same = environment(&state, endpoint, snapshot);
    assert(environment.ensures((&state, endpoint, snapshot), same));
    if !same { return (state, Err(CompositionMergeError::Environment(endpoint))); }
    let rows = files(snapshot);
    assert(files.ensures((snapshot,), rows));
    match rows {
        Err(error) => (state, Err(CompositionMergeError::Files(error))),
        Ok(rows) => merge_composition_files(state, endpoint, rows.as_slice(), prior, write),
    }
}

/// Base completes before candidate; an error retains the exact first endpoint result.
pub fn merge_composition_part<'a, S, T, V: 'a, P, I, E, F, R, W>(
    initial: S, base: Option<&'a T>, candidate: Option<&'a T>,
    present: &P, initialize: &I, environment: &E, files: &F, prior: &R, write: &W)
    -> (out: (S, Result<(), CompositionMergeError<'a>>))
    where P: Fn(&S, CompositionEndpoint) -> bool,
        I: Fn(S, CompositionEndpoint, &'a T) -> S,
        E: Fn(&S, CompositionEndpoint, &'a T) -> bool,
        F: Fn(&'a T) -> Result<Vec<(&'a str, &'a V)>, String>,
        R: Fn(&S, CompositionEndpoint, &'a str, &'a V) -> Option<bool>,
        W: Fn(S, CompositionEndpoint, &'a str, &'a V) -> S,
    requires forall|state: &S, endpoint: CompositionEndpoint| present.requires((state, endpoint)),
        forall|state: S, endpoint: CompositionEndpoint, snapshot: &'a T|
            initialize.requires((state, endpoint, snapshot)),
        forall|state: &S, endpoint: CompositionEndpoint, snapshot: &'a T|
            environment.requires((state, endpoint, snapshot)),
        forall|snapshot: &'a T| files.requires((snapshot,)),
        forall|state: &S, endpoint: CompositionEndpoint, id: &'a str, value: &'a V|
            prior.requires((state, endpoint, id, value)),
        forall|state: S, endpoint: CompositionEndpoint, id: &'a str, value: &'a V|
            write.requires((state, endpoint, id, value)),
    ensures exists|state: S, result: Result<(), CompositionMergeError<'a>>|
        #[trigger] composition_merge_endpoint_result(initial, CompositionEndpoint::Base, base,
            present, initialize, environment, files, prior, write, (state, result))
        && match result {
            Err(error) => out.0 == state && out.1 == Err::<(), CompositionMergeError<'a>>(error),
            Ok(()) => composition_merge_endpoint_result(state, CompositionEndpoint::Candidate, candidate,
                present, initialize, environment, files, prior, write, out),
        },
{
    let (state, result) = merge_composition_endpoint(initial, CompositionEndpoint::Base, base,
        present, initialize, environment, files, prior, write);
    match result {
        Err(error) => (state, Err(error)),
        Ok(()) => merge_composition_endpoint(state, CompositionEndpoint::Candidate, candidate,
            present, initialize, environment, files, prior, write),
    }
}

pub open spec fn optional_text_is(text: Option<&str>, expected: Seq<char>) -> bool {
    match text { Some(text) => text@ == expected, None => false, }
}

fn text_is(text: Option<&str>, expected: &str) -> (same: bool)
    ensures same == optional_text_is(text, expected@),
{
    match text { Some(text) => text == expected, None => false, }
}

pub fn configuration_version(version: Option<u64>) -> (out: Result<u64, &'static str>)
    ensures match out {
        Ok(v) => version == Some(v) && 1 <= v <= 5,
        Err(e) => !(version matches Some(v) && 1 <= v <= 5) &&
            e@ == "unsupported input configuration version"@,
    },
{
    match version {
        Some(v) if v >= 1 && v <= 5 => Ok(v),
        _ => Err("unsupported input configuration version"),
    }
}

pub fn job_scope<'a, B, M>(operation: Option<&'a str>, bindings: Option<&'a B>, filemap: Option<&'a M>,
    fixed: bool) -> (scope: Option<(&'a str, &'a B, &'a M)>)
    ensures match scope {
        Some((ci, rows, map)) => !fixed && operation == Some(ci) && ci@.len() > 0 &&
            bindings == Some(rows) && filemap == Some(map),
        None => fixed || bindings.is_none() || filemap.is_none() ||
            !(operation matches Some(s) && s@.len() > 0),
    },
{
    match (operation, bindings, filemap) {
        (Some(ci), Some(rows), Some(map)) if !fixed && !ci.is_empty() => Some((ci, rows, map)),
        _ => None,
    }
}

pub fn sdk_evidence<T, F: FnOnce(T, T) -> bool>(observed: Option<T>, declared: Option<T>, check: F)
    -> (ok: bool)
    requires forall|a: T, b: T| observed == Some(a) && declared == Some(b) ==> check.requires((a, b)),
    ensures match (observed, declared) {
        (Some(a), Some(b)) => check.ensures((a, b), ok),
        (None, None) => ok,
        _ => !ok,
    },
{
    match (observed, declared) {
        (Some(a), Some(b)) => check(a, b),
        (None, None) => true,
        _ => false,
    }
}

pub fn job_binding(ci: bool, local: bool, from_ci: bool) -> (acquisition: bool)
    ensures acquisition == (ci || (from_ci && local)),
{
    ci || (from_ci && local)
}

pub fn acquisition_binding(admitted: bool, uses_job: bool, allowed: bool, ci: bool)
    -> (out: Result<bool, ()>)
    ensures match out {
        Ok(next) => (!uses_job || allowed) && next == (admitted || (uses_job && ci)),
        Err(()) => uses_job && !allowed,
    },
{
    if uses_job && !allowed { Err(()) } else { Ok(admitted || (uses_job && ci)) }
}

pub fn acquisition_edge(uses_job: bool, allowed: bool) -> (valid: bool)
    ensures valid == (!uses_job || allowed),
{
    !uses_job || allowed
}

/// Every selected consumer must permit projection. A veto has a witness
/// and every preceding row was admitted.
fn all_job_consumers<'a, T, F: Fn(&'a T) -> bool>(rows: &'a [T], allowed: F)
    -> (ok: bool)
    requires forall|i: int| 0 <= i < rows.len() ==> allowed.requires((&rows@[i],)),
    ensures
        ok ==> forall|i: int| 0 <= i < rows.len() ==> allowed.ensures((&rows@[i],), true),
        !ok ==> exists|i: int| 0 <= i < rows.len() && allowed.ensures((&rows@[i],), false)
            && forall|j: int| 0 <= j < i ==> allowed.ensures((&rows@[j],), true),
{
    for i in 0..rows.len()
        invariant
            forall|j: int| 0 <= j < rows.len() ==> allowed.requires((&rows@[j],)),
            forall|j: int| 0 <= j < i ==> allowed.ensures((&rows@[j],), true),
    {
        if !allowed(&rows[i]) {
            assert(allowed.ensures((&rows@[i as int],), false));
            return false;
        }
    }
    true
}

fn configuration_allows_job<F: FnOnce() -> bool>(path: Option<&str>, effective: &str, edges: F)
    -> (ok: bool)
    requires (path matches Some(p) && p@ == effective@) ==> edges.requires(()),
    ensures if path matches Some(p) && p@ == effective@ { edges.ensures((), ok) } else { ok },
{
    !text_is(path, effective) || edges()
}

pub fn admitted_endpoint(single: bool, same_commit: bool) -> (include: bool)
    ensures include == (!single || same_commit),
{
    !single || same_commit
}

pub fn projection<'a, T>(selected: Option<(&'a T, &'a T)>, base: &'a T, candidate: &'a T)
    -> (out: (&'a T, &'a T))
    ensures match selected {
        Some(pair) => out == pair,
        None => out == (base, candidate),
    },
{
    match selected { Some(pair) => pair, None => (base, candidate) }
}

/// Publish the exact pair before recording its dependencies and receipt.
/// Handoff receives that pair only after the receipt itself is retained.
pub fn deliver_composition<P, R, T, W, B, C, D, H>(
    pair: P, write: W, blobs: B, receipt: C, retain: D, handoff: H,
) -> (out: Result<T, String>)
    where W: FnOnce(&P) -> Result<(), String>,
        B: FnOnce(&P) -> Result<(), String>,
        C: FnOnce(&P) -> Result<R, String>,
        D: FnOnce(R) -> Result<(), String>,
        H: FnOnce(P) -> Result<T, String>,
    requires write.requires((&pair,)), blobs.requires((&pair,)),
        blobs.ensures((&pair,), Ok(())) ==> receipt.requires((&pair,)),
        forall|r: R| retain.requires((r,)),
        blobs.ensures((&pair,), Ok(())) ==> handoff.requires((pair,)),
    ensures
        (out matches Err(e) && write.ensures((&pair,), Err(e)))
        || (write.ensures((&pair,), Ok(())) && (
            (out matches Err(e) && blobs.ensures((&pair,), Err(e)))
            || (blobs.ensures((&pair,), Ok(())) && (
                (out matches Err(e) && receipt.ensures((&pair,), Err(e)))
                || exists|r: R| #[trigger] receipt.ensures((&pair,), Ok(r)) && (
                    (out matches Err(e) && retain.ensures((r,), Err(e)))
                    || (retain.ensures((r,), Ok(())) && handoff.ensures((pair,), out))
                )
            ))
        )),
{
    write(&pair)?;
    blobs(&pair)?;
    let original = receipt(&pair)?;
    retain(original)?;
    handoff(pair)
}

pub fn job_identity(collection: Option<&str>, unit: Option<&str>, registered: bool,
    new_unit: bool, new_job: bool, new_source: bool) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == match (collection, unit) {
            (None, None) => true,
            (Some(c), Some(u)) => c@.len() > 0 && u@.len() > 0 && u@ != c@
                && registered && new_unit && new_job && new_source,
            _ => false,
        },
        out matches Err(e) ==> e@ == "E_COMPOSE_ENVIRONMENT: missing, duplicate or unregistered job identity"@,
{
    let valid = match (collection, unit) {
        (None, None) => true,
        (Some(c), Some(u)) => !c.is_empty() && !u.is_empty() && u != c
            && registered && new_unit && new_job && new_source,
        _ => false,
    };
    if valid { Ok(()) } else { Err("E_COMPOSE_ENVIRONMENT: missing, duplicate or unregistered job identity") }
}

pub fn project_identity(acquisition: bool, current: Option<&str>, unit: &str)
    -> (out: Result<bool, &'static str>)
    ensures match out {
        Ok(replace) => replace == acquisition && (acquisition ==> (current matches Some(s) && s@ == unit@)),
        Err(e) => acquisition && !(current matches Some(s) && s@ == unit@)
            && e@ == "E_COMPOSE_ENVIRONMENT: candidate or base job differs from its unit original"@,
    },
{
    if !acquisition { Ok(false) }
    else if text_is(current, unit) { Ok(true) }
    else { Err("E_COMPOSE_ENVIRONMENT: candidate or base job differs from its unit original") }
}

pub fn include_import(required: bool, declared: bool) -> (out: bool)
    ensures out == (required || !declared),
{
    required || !declared
}

pub fn admit_alias_evidence(same_system: bool, has_system: bool, length: bool, sdk: bool)
    -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (same_system && (!has_system || length) && sdk),
        out matches Err(e) ==> e@ == if !same_system || (has_system && !length) {
            "Linux system alias evidence differs from the fixed declaration"@
        } else { "SDK alias evidence differs from the fixed declaration"@ },
{
    if !same_system || (has_system && !length) {
        Err("Linux system alias evidence differs from the fixed declaration")
    } else if !sdk { Err("SDK alias evidence differs from the fixed declaration") }
    else { Ok(()) }
}

pub enum InputDeclaration {
    Valid,
    InvalidPresence,
    InvalidDigest,
}

/// The adapter keeps JSON absence distinct from a supplied non-string value.
pub fn admit_input_declaration(version: u64, has_presence: bool, presence: Option<&str>,
    has_digest: bool, digest_valid: bool) -> (result: InputDeclaration)
    ensures ({
        let present = (version == 1 && !has_presence)
            || (2 <= version <= 5 && optional_text_is(presence, "present"@));
        let absent = 2 <= version <= 5 && optional_text_is(presence, "absent"@);
        result == if !absent && !present { InputDeclaration::InvalidPresence }
            else if if absent || version == 5 { has_digest } else { !has_digest || !digest_valid }
            { InputDeclaration::InvalidDigest }
            else { InputDeclaration::Valid }
    }),
{
    let modern = 2 <= version && version <= 5;
    let absent = modern && text_is(presence, "absent");
    let present = (version == 1 && !has_presence) || (modern && text_is(presence, "present"));
    if !absent && !present {
        InputDeclaration::InvalidPresence
    } else if if absent || version == 5 { has_digest } else { !has_digest || !digest_valid } {
        InputDeclaration::InvalidDigest
    } else {
        InputDeclaration::Valid
    }
}

pub fn admit_json_original(length: u64) -> (out: Result<(), String>)
    ensures out.is_ok() == (length <= 64 * 1024 * 1024),
        match out { Err(error) => error@ == "E_COMPOSE_BOUND: JSON original exceeds bound"@, _ => true, },
{
    if length > 64 * 1024 * 1024 {
        Err("E_COMPOSE_BOUND: JSON original exceeds bound".to_string())
    } else { Ok(()) }
}

fn read_original_with_limit<T, F: FnOnce() -> Result<T, String>>(length: u64, read: F)
    -> (out: Result<T, String>)
    requires length <= 64 * 1024 * 1024 ==> read.requires(()),
    ensures if length > 64 * 1024 * 1024 {
        out matches Err(e) && e@ == "E_COMPOSE_BOUND: JSON original exceeds bound"@
    } else { read.ensures((), out) },
{
    admit_json_original(length)?;
    read()
}

pub fn admit_manifest(schema: &str, count: usize) -> (out: Result<(), String>)
    ensures out.is_ok() == (schema@ == "chrono-input-composition/v1"@ && 0 < count <= 4096),
        match out { Err(error) => error@ == "E_COMPOSE_MANIFEST: schema/count"@, _ => true, },
{
    if schema != "chrono-input-composition/v1" || count == 0 || count > 4096 {
        Err("E_COMPOSE_MANIFEST: schema/count".to_string())
    } else { Ok(()) }
}

pub fn admit_output_paths(output: &str, receipt: &str) -> (out: Result<(), String>)
    ensures out.is_ok() == (output@ != receipt@),
        match out { Err(error) => error@ == "E_COMPOSE_PATH: output/receipt collision"@, _ => true, },
{
    if output == receipt {
        Err("E_COMPOSE_PATH: output/receipt collision".to_string())
    } else { Ok(()) }
}

pub fn admit_pair_digest(actual: &str, expected: &str) -> (out: Result<(), String>)
    ensures out.is_ok() == (actual@ == expected@),
        match out { Err(error) => error@ == "E_COMPOSE_ORIGINAL: pair digest differs"@, _ => true, },
{
    if actual == expected { Ok(()) }
    else { Err("E_COMPOSE_ORIGINAL: pair digest differs".to_string()) }
}

pub fn admit_single_endpoint(commit: Option<&str>, base: &str, candidate: &str)
    -> (out: Result<(), String>)
    ensures out.is_ok() == (optional_text_is(commit, base@) || optional_text_is(commit, candidate@)),
        match out { Err(error) => error@ == "E_COMPOSE_HEADER: snapshot outside fixed endpoints"@, _ => true, },
{
    if text_is(commit, base) || text_is(commit, candidate) { Ok(()) }
    else { Err("E_COMPOSE_HEADER: snapshot outside fixed endpoints".to_string()) }
}

pub fn admit_pair_fields(count: Option<usize>, has_base: bool, has_candidate: bool)
    -> (out: Result<(), String>)
    ensures out.is_ok() == (count == Some(2usize) && has_base && has_candidate),
        match out { Err(error) => error@ == "E_COMPOSE_PAIR: exact endpoints required"@, _ => true, },
{
    if count == Some(2usize) && has_base && has_candidate { Ok(()) }
    else { Err("E_COMPOSE_PAIR: exact endpoints required".to_string()) }
}

/// Only single snapshots have a schema at the top level. Check their shape
/// before their commit, and never treat a malformed snapshot as a pair.
fn source_layout<F: FnOnce() -> Result<(), String>>(
    single: bool, shape: F, commit: Option<&str>, base: &str, candidate: &str,
    count: Option<usize>, has_base: bool, has_candidate: bool,
) -> (out: Result<(), String>)
    requires single ==> shape.requires(()),
    ensures if single {
        (out.is_err() && shape.ensures((), out)) ||
        (shape.ensures((), Ok(())) && if optional_text_is(commit, base@)
            || optional_text_is(commit, candidate@) { out.is_ok() }
            else { out matches Err(e) && e@ == "E_COMPOSE_HEADER: snapshot outside fixed endpoints"@ })
    } else if count == Some(2usize) && has_base && has_candidate {
        out.is_ok()
    } else { out matches Err(e) && e@ == "E_COMPOSE_PAIR: exact endpoints required"@ },
{
    if single {
        shape()?;
        admit_single_endpoint(commit, base, candidate)
    } else {
        admit_pair_fields(count, has_base, has_candidate)
    }
}

pub struct SnapshotHeader<'a> {
    pub digest: Option<&'a str>,
    pub selection_present: bool,
    pub effective_present: bool,
    pub effective: Option<&'a str>,
}

pub fn admit_snapshot_identity(schema: Option<&str>, commit: Option<&str>, config: Option<&str>,
    expected_schema: &str, expected_commit: &str, expected_config: &str)
    -> (out: Result<(), String>)
    ensures out.is_ok() == (optional_text_is(schema, expected_schema@)
        && optional_text_is(commit, expected_commit@) && optional_text_is(config, expected_config@)),
        match out { Err(error) => error@ == "configuration/endpoint/selector mismatch"@, _ => true, },
{
    if text_is(schema, expected_schema) && text_is(commit, expected_commit) && text_is(config, expected_config) {
        Ok(())
    } else { Err("configuration/endpoint/selector mismatch".to_string()) }
}

pub open spec fn snapshot_header_admitted(observed: SnapshotHeader, digest: Seq<char>, selected: bool,
    selection_equal: bool, effective: Seq<char>) -> bool
{
    optional_text_is(observed.digest, digest)
        && if selected { selection_equal && optional_text_is(observed.effective, effective) }
        else { !observed.selection_present && !observed.effective_present }
}

/// JSON selector equality is an observation; this root owns its admission together with every header.
pub fn admit_snapshot_header(observed: &SnapshotHeader, digest: &str,
    selected: bool, selection_equal: bool, effective: &str)
    -> (out: Result<(), String>)
    ensures out.is_ok() == snapshot_header_admitted(*observed, digest@, selected, selection_equal, effective@),
        match out { Err(error) => error@ == "configuration/endpoint/selector mismatch"@, _ => true, },
{
    let identity = text_is(observed.digest, digest);
    let selector = if selected { selection_equal && text_is(observed.effective, effective) }
        else { !observed.selection_present && !observed.effective_present };
    if identity && selector { Ok(()) }
    else { Err("configuration/endpoint/selector mismatch".to_string()) }
}

pub fn admit_imported_blob(actual: Option<&str>, actual_length: Option<u64>,
    expected: &str, expected_length: u64) -> (out: Result<(), String>)
    ensures out.is_ok() == (optional_text_is(actual, expected@) && actual_length == Some(expected_length)),
        match out { Err(error) => error@ == "E_COMPOSE_BLOB: original identity differs"@, _ => true, },
{
    let matches = match (actual, actual_length) {
        (Some(actual), Some(length)) => super::blob_identity_matches(actual, length, expected, expected_length),
        _ => false,
    };
    if matches { Ok(()) }
    else { Err("E_COMPOSE_BLOB: original identity differs".to_string()) }
}

/// Error text is the original suffix; the caller only renders the endpoint and input ID.
pub fn admit_imported_input(absent: bool, presence: Option<&str>,
    digest_equal: bool) -> (out: Result<(), String>)
    ensures out.is_ok() == (if absent { optional_text_is(presence, "absent"@) }
            else { !optional_text_is(presence, "absent"@) && digest_equal }),
        match out { Err(error) => error@ == (if absent { "unexpected absence"@ }
            else { "digest/presence mismatch"@ }), _ => true, },
{
    if absent {
        if text_is(presence, "absent") { Ok(()) } else { Err("unexpected absence".to_string()) }
    } else if text_is(presence, "absent") || !digest_equal {
        Err("digest/presence mismatch".to_string())
    } else { Ok(()) }
}
pub struct CompositionSources<S, O> {
    pub state: S,
    pub originals: Vec<O>,
    pub seen: BTreeSet<String>,
}

impl<S, O> CompositionSources<S, O> {
    pub fn new(state: S) -> (out: Self)
        ensures out.state == state, out.originals@ == Seq::<O>::empty(),
            out.seen@ == Set::<String>::empty(), btree_set_inv(&out.seen),
    {
        Self { state, originals: Vec::new(), seen: BTreeSet::new() }
    }
}

#[verifier::opaque]
#[verifier::prophetic]
pub open spec fn composition_source_step_result<S, X, T, O, H, I, M>(
    initial: CompositionSources<S, O>, row: &X, hash: &H, import: &I, merge: &M,
    out: (CompositionSources<S, O>, Result<(), String>)) -> bool
    where H: Fn(S, &X) -> (S, Result<String, String>),
        I: Fn(S, &X) -> (S, Result<(T, O), String>),
        M: Fn(S, T) -> (S, Result<(), String>),
{
    exists|hashed: S, digest: Result<String, String>|
        #[trigger] hash.ensures((initial.state, row), (hashed, digest))
        && match digest {
            Err(error) => out.0.state == hashed
                && out.0.originals@ == initial.originals@
                && out.0.seen@ == initial.seen@
                && out.1 == Err::<(), String>(error),
            Ok(key) => if initial.seen.deep_view().contains(key@) {
                out.0.state == hashed && out.0.originals@ == initial.originals@
                    && out.0.seen@ == initial.seen@
                    && match out.1 {
                        Err(error) => error@ == "E_COMPOSE_ORIGINAL: duplicate source"@,
                        _ => false,
                    }
            } else {
                out.0.seen@ == initial.seen@.insert(key)
                    && exists|imported: S, importing: Result<(T, O), String>|
                        #[trigger] import.ensures((hashed, row), (imported, importing))
                        && match importing {
                            Err(error) => out.0.state == imported
                                && out.0.originals@ == initial.originals@
                                && out.1 == Err::<(), String>(error),
                            Ok((part, original)) => out.0.originals@
                                == initial.originals@.push(original)
                                && merge.ensures((imported, part), (out.0.state, out.1)),
                        }
            },
        }
}

/// 按原顺序计算摘要、拒绝重复、导入、记录原件，再合并；保留每阶段首错与状态。
pub fn compose_source_step<S, X, T, O, H, I, M>(
    progress: CompositionSources<S, O>, row: &X, hash: &H, import: &I, merge: &M,
) -> (out: (CompositionSources<S, O>, Result<(), String>))
    where H: Fn(S, &X) -> (S, Result<String, String>),
        I: Fn(S, &X) -> (S, Result<(T, O), String>),
        M: Fn(S, T) -> (S, Result<(), String>),
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_set_inv(&progress.seen),
        forall|state: S, row: &X| hash.requires((state, row)),
        forall|state: S, row: &X| import.requires((state, row)),
        forall|state: S, part: T| merge.requires((state, part)),
    ensures btree_set_inv(&out.0.seen),
        composition_source_step_result(progress, row, hash, import, merge, out),
{
    broadcast use vstd::std_specs::btree::lemma_btree_set_insert_ensures_if_obeys_cmp_deep_eq;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    reveal(composition_source_step_result);
    let ghost initial = progress;
    let CompositionSources { state, mut originals, mut seen } = progress;
    let (state, digest) = hash(state, row);
    let ghost hashed = state;
    let ghost hashing = digest;
    assert(hash.ensures((initial.state, row), (hashed, hashing)));
    let key = match digest {
        Err(error) => return (CompositionSources { state, originals, seen }, Err(error)),
        Ok(key) => key,
    };
    let ghost identity = key;
    if !seen.insert(key) {
        assert(seen@ =~= initial.seen@);
        return (CompositionSources { state, originals, seen },
            Err("E_COMPOSE_ORIGINAL: duplicate source".to_string()));
    }
    let (state, importing) = import(state, row);
    let ghost imported = state;
    let ghost import_result = importing;
    assert(import.ensures((hashed, row), (imported, import_result)));
    let (part, original) = match importing {
        Err(error) => return (CompositionSources { state, originals, seen }, Err(error)),
        Ok(value) => value,
    };
    originals.push(original);
    let (state, result) = merge(state, part);
    assert(merge.ensures((imported, part), (state, result)));
    (CompositionSources { state, originals, seen }, result)
}

#[verifier::prophetic]
pub open spec fn composition_sources_prefix<S, X, T, O, H, I, M>(
    rows: Seq<X>, states: Seq<CompositionSources<S, O>>,
    initial: CompositionSources<S, O>, hash: &H, import: &I, merge: &M) -> bool
    where H: Fn(S, &X) -> (S, Result<String, String>),
        I: Fn(S, &X) -> (S, Result<(T, O), String>),
        M: Fn(S, T) -> (S, Result<(), String>),
{
    0 < states.len() <= rows.len() + 1 && states[0] == initial
        && forall|i: int| 0 <= i < states.len() - 1 ==>
            #[trigger] composition_source_step_result(states[i], &rows[i], hash, import, merge,
                (states[i + 1], Ok::<(), String>(())))
}

/// 完整遍历实际来源库存；只在全部来源成功后返回成功，首错不消费后续来源。
pub fn compose_sources<S, X, T, O, H, I, M>(
    progress: CompositionSources<S, O>, rows: &[X], hash: &H, import: &I, merge: &M,
) -> (out: (CompositionSources<S, O>, Result<(), String>))
    where H: Fn(S, &X) -> (S, Result<String, String>),
        I: Fn(S, &X) -> (S, Result<(T, O), String>),
        M: Fn(S, T) -> (S, Result<(), String>),
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_set_inv(&progress.seen),
        forall|state: S, row: &X| hash.requires((state, row)),
        forall|state: S, row: &X| import.requires((state, row)),
        forall|state: S, part: T| merge.requires((state, part)),
    ensures exists|states: Seq<CompositionSources<S, O>>|
        #[trigger] composition_sources_prefix(rows@, states, progress, hash, import, merge)
        && match out.1 {
            Ok(()) => states.len() == rows.len() + 1 && out.0 == states.last(),
            Err(error) => states.len() <= rows.len()
                && composition_source_step_result(states.last(), &rows@[states.len() - 1],
                    hash, import, merge, (out.0, Err::<(), String>(error))),
        },
{
    let ghost initial = progress;
    let mut current = progress;
    let ghost states = seq![initial];
    let mut i = 0usize;
    while i < rows.len()
        invariant initial == progress, i <= rows.len(), states.len() == i + 1,
            states.last() == current, btree_set_inv(&current.seen),
            composition_sources_prefix(rows@, states, initial, hash, import, merge),
            vstd::laws_cmp::obeys_cmp::<String>(),
            forall|state: S, row: &X| hash.requires((state, row)),
            forall|state: S, row: &X| import.requires((state, row)),
            forall|state: S, part: T| merge.requires((state, part)),
        decreases rows.len() - i,
    {
        let ghost before = current;
        let (next, result) = compose_source_step(current, &rows[i], hash, import, merge);
        let ghost original = result;
        assert(composition_source_step_result(before, &rows@[i as int], hash, import, merge,
            (next, original)));
        match result {
            Err(error) => {
                let out = (next, Err(error));
                assert(states.len() <= rows.len());
                assert(composition_sources_prefix(rows@, states, progress, hash, import, merge));
                assert(composition_source_step_result(states.last(), &rows@[states.len() - 1],
                    hash, import, merge, (out.0, Err::<(), String>(error))));
                assert(out.1 == Err::<(), String>(error));
                return out;
            },
            Ok(value) => {
                assert(value == ());
                assert(original == Ok::<(), String>(value));
                assert(original == Ok::<(), String>(()));
                assert(before == states.last());
                assert(composition_source_step_result(states.last(), &rows@[i as int],
                    hash, import, merge, (next, Ok::<(), String>(()))) );
                proof {
                    let previous = states;
                    states = states.push(next);
                    assert forall|j: int| 0 <= j < states.len() - 1 implies
                        #[trigger] composition_source_step_result(states[j], &rows@[j],
                            hash, import, merge, (states[j + 1], Ok::<(), String>(()))) by {
                        if j < previous.len() - 1 {
                            assert(composition_source_step_result(previous[j], &rows@[j],
                                hash, import, merge, (previous[j + 1], Ok::<(), String>(()))) );
                        }
                    }
                }
                current = next;
            },
        }
        i += 1;
    }
    (current, Ok(()))
}

}

#[cfg(not(verus_keep_ghost))]
impl CompositionInputRows for Vec<Value> {
    // verus-boundary 3a3127e426b810b2d1774aa4063ff2231e717df83827ca551b8849a57694eef5 Read the JSON row count used by the verified search.
    fn len(&self) -> usize {
        Vec::len(self)
    }

    // verus-boundary 9640fa9a95b555f4337871fd4df60872c1750c4356d6e57bdcb570829d6cb4e7 Read the JSON string ID at the search index.
    fn id(&self, index: usize) -> Option<&str> {
        self[index]["id"].as_str()
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Original {
    pub path: String,
    pub sha256: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArtifactTransport {
    pub source_directory: String,
    pub directory: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Source {
    pub pair: Original,
    #[serde(default)]
    pub transport: Option<ArtifactTransport>,
    #[serde(default)]
    pub artifacts: Option<Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unit_job: Option<UnitJob>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnitJob {
    pub unit: String,
    pub job: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub schema: String,
    pub sources: Vec<Source>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub collection_job: Option<String>,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 296493459d009477bd766dad820679a7bc44281519f05953d75805b737370d8f Bind retained metadata and the filesystem read to read_original_with_limit.
fn bounded(root: &Store, path: &str) -> Result<Vec<u8>, String> {
    root.retain(path)?;
    let p = no_symlink_parents(root, path)?;
    let length = fs::metadata(&p).map_err(|e| e.to_string())?.len();
    read_original_with_limit(length, || fs::read(p).map_err(|e| e.to_string()))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e448b66f830009d83b73b5be0087433d8a850c278b0d73c667e62fcec24a3677 Request original bytes from the retention service and forward them to the verified digest check.
fn source_bytes(root: &Store, source: &Source) -> Result<Vec<u8>, String> {
    let original:String=root.call(value!({"operation":"read-original","original":source.pair,"transport":source.transport,"artifacts":source.artifacts}))?;
    let raw = original.into_bytes();
    admit_pair_digest(&sha256(&raw), &source.pair.sha256)?;
    Ok(raw)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5b5823f78f775cbbd0ec662af34e155308bee61030cceea2d93b09e582bec5ea Supply artifact and local retention callbacks to the verified transfer, fallback and blob identity checks.
fn import_blob(root: &Store, f: &Value, source: &Source) -> Result<Value, String> {
    let reference = captured_blob(f, "E_COMPOSE_ORIGINAL: capture blob reference required")?;
    let blob = transfer_reference(reference, |(path, digest, length)| {
        let staged = transfer_reference(source.artifacts.as_ref(), |a| {
            let (stage, actual, copied) = custody::StagedBlob::copy_original(
                root,
                length,
                a,
                path,
                source.transport.as_ref(),
            )?;
            admit_imported_blob(Some(&actual), Some(copied), digest, length)?;
            publish_blob(root, &stage.path, actual, copied)
        })?;
        let observed = prefer(staged, || {
            let original = Original {
                path: path.into(),
                sha256: digest.into(),
            };
            let p = root.call::<String>(value!({"operation":"resolve-original","original":original,"transport":source.transport}))?;
            root.retain(&p)?;
            let observed = store(root, &no_symlink_parents(root, &p)?)?;
            admit_imported_blob(
                observed["sha256"].as_str(),
                observed["length"].as_u64(),
                digest,
                length,
            )?;
            Ok(observed)
        })?;
        Ok(observed["blob"].clone())
    })?;
    let mut imported = f.clone();
    if let Some(blob) = blob {
        imported["blob"] = blob;
    }
    Ok(imported)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f321d01ec70726773388d97fa2c50712ee30b49f7b5f3662ed160480930e320f Decode retained JSON bytes before the verified manifest schema and size check.
pub(crate) fn manifest(root: &Store, path: &str) -> Result<(Vec<u8>, Manifest), String> {
    let raw = bounded(root, path)?;
    let manifest: Manifest = crate::files::decode(&raw)?;
    admit_manifest(&manifest.schema, manifest.sources.len())?;
    Ok((raw, manifest))
}
/// Compose only consumes the selected endpoint configuration and its captured inputs.
#[cfg(not(verus_keep_ghost))]
pub(crate) struct SnapshotEndpoint<'a> {
    config: &'a Value,
    filemap: Option<&'a Value>,
    profile: crate::selection::InputProfile,
    effective_path: &'a str,
    selection: Option<&'a Value>,
    schema: &'static str,
    inputs: &'a Vec<Value>,
    declared_ids: BTreeSet<String>,
}

#[cfg(not(verus_keep_ghost))]
impl<'a> SnapshotEndpoint<'a> {
    // verus-boundary 2d375843859feddde24be6173aeb46dfb3465140371dc99972e2411aac00b6cd Resolve serde endpoint references and obtain the registered profile for the snapshot.
    pub(crate) fn from_snapshot(
        root: &Path,
        snapshot: &'a crate::selection::Endpoint,
        inspect: bool,
    ) -> Result<Self, String> {
        let config = snapshot.effective_config()?;
        let filemap = config["registries"]["filemap"]
            .as_str()
            .and_then(|path| snapshot.values.get(path));
        Self::from_config(
            config,
            filemap,
            crate::selection::input_profile(root, config, inspect)?,
            &snapshot.effective_path,
            snapshot.selection.as_ref(),
        )
    }

    // verus-boundary 5dfaf9fb32df5081ff6ebc27da43272ea2f99cacf2f6b92524df66fa291c5aef Feed JSON declarations and duplicate set observations to verified ordered version and declaration checks.
    fn from_config(
        config: &'a Value,
        filemap: Option<&'a Value>,
        profile: crate::selection::InputProfile,
        effective_path: &'a str,
        selection: Option<&'a Value>,
    ) -> Result<Self, String> {
        let version = configuration_version(config["schema_version"].as_u64())?;
        let inputs = config["environment"]["inputs"]
            .as_array()
            .ok_or("inputs missing")?;
        let (_, declared_ids) = retained_shape::validate_entries(
            (inputs.iter(), BTreeSet::new()),
            inputs.len(),
            |(mut rows, mut declared_ids)| {
                let input = rows.next().ok_or("input id missing")?;
                let id = input["id"]
                    .as_str()
                    .filter(|s| !s.is_empty())
                    .ok_or("input id missing")?;
                files::admit_component(declared_ids.insert(id.to_owned()), || {
                    format!("duplicate input ID {id}")
                })?;
                let presence = input.get("presence");
                let digest = input.get("sha256");
                match admit_input_declaration(
                    version,
                    presence.is_some(),
                    presence.and_then(Value::as_str),
                    digest.is_some() || (version == 5 && input.get("length").is_some()),
                    digest.is_some_and(|value| {
                        value.is_null() || value.as_str().is_some_and(wire::is_digest)
                    }),
                ) {
                    InputDeclaration::Valid => {}
                    InputDeclaration::InvalidPresence => {
                        return Err(format!("invalid presence for input {id}"));
                    }
                    InputDeclaration::InvalidDigest => {
                        return Err(format!("invalid declared digest for input {id}"));
                    }
                }
                Ok::<_, String>((rows, declared_ids))
            },
        )?;
        Ok(Self {
            filemap,
            config,
            profile,
            effective_path,
            selection,
            schema: crate::snapshot::snapshot_schema_for(version, selection.is_some()),
            inputs,
            declared_ids,
        })
    }
}

/// A source captured in CI may register a local alternative that did not run.
/// Other consumers share their original job value across units.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5fa7265a489e0f71752ad5c0c3861aa4683e722d91265a875799bc59113bc277 Supply JSON fields to verified job bindings, all_job_consumers and configuration_allows_job for the effective FILEMAP.
fn job_is_acquisition_only(
    config: &Value,
    filemap: Option<&Value>,
    effective_path: &str,
    environment: &Value,
) -> bool {
    let methods = &config["canonical_check"]["inputs"];
    let Some((ci, bindings, map)) = job_scope(
        methods["ci"]["operation"].as_str(),
        config["input_closure"]["bindings"].as_array(),
        filemap,
        config["environment"]["values"].get("GITHUB_JOB").is_some(),
    ) else {
        return false;
    };
    let ci = format!("operation:{ci}");
    let local = methods["local"]["operation"]
        .as_str()
        .filter(|op| !op.is_empty())
        .map(|op| format!("operation:{op}"));
    let ci_source = environment["CHRONO_CHECK_SOURCE"] == "ci";
    let acquisition = |consumer: &Value| {
        consumer
            .as_str()
            .is_some_and(|id| job_binding(id == ci, local.as_deref() == Some(id), ci_source))
    };
    let accepted = retained_shape::validate_entries(
        (bindings.iter(), false),
        bindings.len(),
        |(mut rows, admitted)| {
            let binding = rows.next().ok_or(())?;
            let uses_job = binding["inputs"]
                .as_array()
                .is_some_and(|inputs| inputs.iter().any(|input| input == "environment:GITHUB_JOB"));
            let next = acquisition_binding(
                admitted,
                uses_job,
                acquisition(&binding["consumer"]),
                binding["consumer"] == ci,
            )?;
            Ok::<_, ()>((rows, next))
        },
    );
    let Ok((_, true)) = accepted else {
        return false;
    };
    let allowed = |edge: &Value| {
        acquisition_edge(
            edge["from"] == "environment:GITHUB_JOB",
            acquisition(&edge["to"]),
        )
    };
    let project = map["project_edges"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    let configurations = map["configuration_edges"]["configurations"]
        .as_array()
        .map_or(&[][..], Vec::as_slice);
    all_job_consumers(project, allowed)
        && all_job_consumers(configurations, |row| {
            configuration_allows_job(row["config"].as_str(), effective_path, || {
                let edges = row["edges"].as_array().map_or(&[][..], Vec::as_slice);
                all_job_consumers(edges, allowed)
            })
        })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 10d8144d8a05fc90028722adbf0abcfc52b13c0d253efb2273cc8eb35693ad46 Supply registration and set insertion observations to the ordered job identity checks.
pub fn admit_jobs(manifest: &Manifest, config: &Value) -> Result<(), String> {
    let collection = manifest.collection_job.as_deref();
    files::admit_component(collection != Some(""), || {
        "E_COMPOSE_ENVIRONMENT: empty collection job".into()
    })?;
    let _ = retained_shape::validate_entries(
        (
            manifest.sources.iter(),
            BTreeSet::new(),
            BTreeSet::new(),
            BTreeSet::new(),
        ),
        manifest.sources.len(),
        |(mut rows, mut units, mut jobs, mut originals)| {
            let source = rows.next().ok_or("missing source")?;
            let entry = source.unit_job.as_ref();
            job_identity(
                collection,
                entry.map(|e| e.job.as_str()),
                entry.is_some_and(|e| config["execution_units"]["units"].get(&e.unit).is_some()),
                entry.is_some_and(|e| units.insert(&e.unit)),
                entry.is_some_and(|e| jobs.insert(&e.job)),
                entry.is_some() && originals.insert(&source.pair.sha256),
            )?;
            Ok::<_, String>((rows, units, jobs, originals))
        },
    )?;
    Ok(())
}

/// Project an acquisition-only identity into the real collection entry. The unit
/// snapshot remains retained byte-for-byte and the receipt identifies both jobs.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 92d760b5b9aa7c4cb87bdb913fb286d4c2af746eff18192dba41083d204334ff Write the collection job into the JSON environment only when project_identity permits replacement.
pub fn project_job_environment(
    config: &Value,
    filemap: Option<&Value>,
    effective_path: &str,
    environment: &mut Value,
    unit_job: &str,
    collection_job: &str,
) -> Result<(), String> {
    if project_identity(
        job_is_acquisition_only(config, filemap, effective_path, environment),
        environment.get("GITHUB_JOB").and_then(Value::as_str),
        unit_job,
    )? {
        environment["GITHUB_JOB"] = value!(collection_job);
    }
    Ok(())
}

#[cfg(all(feature = "test-support", not(verus_keep_ghost)))]
// verus-boundary 4cb74666e09687bf87e7c2c60e6aa69404da9c9d44e3ed76e5157a6d204fc963 Bind the test responder and fixture documents to production import and workspace release.
pub fn import_test_pair(
    root: &Path,
    source: &Source,
    config: &str,
    commits: [&str; 2],
    declarations: [&Value; 2],
    required: [&BTreeSet<String>; 2],
    responder: fn(&Path, Value) -> Result<Value, String>,
) -> Result<(Value, Value), String> {
    let mut root = Store::open(root)?;
    root.responder = Some(responder);
    let endpoint = |declaration| {
        SnapshotEndpoint::from_config(
            declaration,
            None,
            crate::selection::InputProfile {
                credential_environment: BTreeSet::new(),
                has_execution_units: Some(true),
            },
            config,
            None,
        )
    };
    let old = endpoint(declarations[0])?;
    let new = endpoint(declarations[1])?;
    let result = import_source(
        &root,
        source,
        None,
        config,
        [
            (commits[0], &old, required[0]),
            (commits[1], &new, required[1]),
        ],
    );
    when_needed(result.is_ok(), || root.release_stage())?;
    result
}

/// Import addressed capture data, never execute its historical producer/judges.
/// A source is an original snapshot at either endpoint or an exact endpoint pair.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 75aadf00a5443d95dcc236de7a5711cdce0ea9de85398e71a1410f4e022d22af Supply retained bytes, snapshot_shape and JSON fields to source_layout, endpoint checks and ordered import.
fn import_source(
    root: &Store,
    source: &Source,
    collection_job: Option<&str>,
    config: &str,
    endpoints: [(&str, &SnapshotEndpoint<'_>, &BTreeSet<String>); 2],
) -> Result<(Value, Value), String> {
    let bytes = source_bytes(root, source)?;
    let v = json(&bytes)?;
    let single = v.get("schema").is_some();
    source_layout(
        single,
        || snapshot_shape(&v),
        v["commit"].as_str(),
        endpoints[0].0,
        endpoints[1].0,
        v.as_object().map(|m| m.len()),
        v.get("base").is_some(),
        v.get("candidate").is_some(),
    )?;
    let originals = ".chrono-harness/state/inputs/originals";
    fs::create_dir_all(state(root, originals)?).map_err(|e| e.to_string())?;
    let retained_path = format!("{originals}/pair-{}.json", sha256(&bytes));
    publish_bytes(root, &retained_path, &bytes)?;
    let retained = Original {
        path: retained_path,
        sha256: sha256(&bytes),
    };
    let mut original =
        value!({"source":source.pair,"retained":retained,"transport":source.transport});
    if let Some(job) = &source.unit_job {
        original["unit_job"] = serde_json::to_value(job).map_err(|e| e.to_string())?;
    }
    let pair = value!({});
    let rows = ["base", "candidate"].into_iter().zip(endpoints);
    let (_, pair) = retained_shape::validate_entries((rows, pair), 2, |(mut rows, mut pair)| {
        let (name, (commit, r, required)) = rows.next().ok_or("missing endpoint")?;
        if !admitted_endpoint(single, v["commit"] == commit) {
            return Ok((rows, pair));
        }
        let snapshot = if single { &v } else { &v[name] };
        when_needed(!single, || snapshot_shape(snapshot))?;
        admit_snapshot_identity(
            snapshot["schema"].as_str(),
            snapshot["commit"].as_str(),
            snapshot["config_path"].as_str(),
            r.schema,
            commit,
            config,
        )
        .map_err(|error| format!("E_COMPOSE_HEADER: {name} {error}"))?;
        admit_snapshot_header(
            &SnapshotHeader {
                digest: snapshot["config_digest"].as_str(),
                selection_present: snapshot.get("selection").is_some(),
                effective_present: snapshot.get("effective_config_path").is_some(),
                effective: snapshot["effective_config_path"].as_str(),
            },
            &wire::digest(r.config)?,
            r.selection.is_some(),
            Some(&snapshot["selection"]) == r.selection,
            r.effective_path,
        )
        .map_err(|error| format!("E_COMPOSE_HEADER: {name} {error}"))?;
        crate::snapshot::bind_environment(
            &r.profile.credential_environment,
            r.config,
            &snapshot["environment"],
        )?;
        pair[name] = snapshot.clone();
        pair[name]["files"] = value!({});
        if let (Some(collection), Some(unit)) = (collection_job, &source.unit_job) {
            project_job_environment(
                r.config,
                r.filemap,
                r.effective_path,
                &mut pair[name]["environment"],
                &unit.job,
                collection,
            )?;
        }
        let files: Vec<_> = snapshot["files"]
            .as_object()
            .ok_or("snapshot files")?
            .iter()
            // Originals may carry extra registered rows from a broader capture.
            // Unknown IDs still go through the importer's declaration check.
            .filter(|(id, _)| include_import(required.contains(*id), r.declared_ids.contains(*id)))
            .map(|(id, file)| (id.as_str(), file))
            .collect();
        let (next, imported) = import_composition_files(
            pair,
            files.as_slice(),
            &|state, id| {
                (
                    state,
                    find_composition_input(r.inputs, id).map(|index| &r.inputs[index]),
                )
            },
            &|state, file| (state, import_blob(root, file, source)),
            &|state, declared: &Value, observed: &Value| {
                let sdk_matches = sdk_evidence(
                    observed.get("sdk_alias"),
                    declared.get("sdk_alias"),
                    |observed, fixed| {
                        let parse = |value: &Value| {
                            serde_json::from_value::<crate::files::SdkAlias>(value.clone())
                        };
                        match (parse(observed), parse(fixed), declared["location"].as_str()) {
                            (Ok(alias), Ok(declaration), Some(location)) => alias
                                .bind_declaration(
                                    &declaration,
                                    location,
                                    r.config["schema_version"] == 5,
                                )
                                .is_some(),
                            _ => false,
                        }
                    },
                );
                let aliases = admit_alias_evidence(
                    observed.get("system_alias") == declared.get("system_alias"),
                    declared.get("system_alias").is_some(),
                    r.config["schema_version"] == 5 || observed["length"] == declared["length"],
                    sdk_matches,
                );
                (
                    state,
                    aliases.map_err(String::from).and_then(|()| {
                        admit_imported_input(
                            observed["absent"] == true,
                            declared["presence"].as_str(),
                            r.config["schema_version"] == 5
                                || observed["sha256"] == declared["sha256"],
                        )
                    }),
                )
            },
            &|mut state: Value, id, observed| {
                state[name]["files"][id] = observed;
                state
            },
        );
        pair = next;
        imported.map_err(|error| error.render(name, &|parts: [&str; 6]| parts.concat()))?;
        Ok::<_, String>((rows, pair))
    })?;
    Ok((pair, original))
}

/// No live business inputs, SDK probes or inferred dependencies are consulted.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 75e1f128846e6dbf49f3f268871aa77c6b84e501918edd8f1408b0d12f46cf7e Bind retention, JSON and digest operations to verified projection, source merging, endpoint coverage and receipt order.
pub fn compose(
    root: &Path,
    config: &str,
    base: &str,
    candidate: &str,
    manifest_path: &str,
    output: &str,
    receipt: &str,
) -> Result<Produced, String> {
    let ownership = Store::open(root)?;
    let root = &ownership;
    output_path(root, output)?;
    output_path(root, receipt)?;
    admit_output_paths(output, receipt)?;
    // The session opened by manifest retention can later stream into this directory.
    root.stage_directory()?;
    let (raw, manifest) = manifest(root, manifest_path)?;
    let endpoints = crate::selection::endpoints(
        root,
        config,
        base,
        candidate,
        crate::selection::REGISTRY_VIEWS,
    )?;
    let old = SnapshotEndpoint::from_snapshot(root, &endpoints[0], false)?;
    let new = SnapshotEndpoint::from_snapshot(root, &endpoints[1], true)?;
    admit_jobs(&manifest, new.config)?;
    let collection_inputs = when_needed(
        new.profile
            .has_execution_units
            .ok_or("missing execution unit projection")?,
        || {
            crate::selection::registered_collection_inputs(
                root,
                config,
                base,
                candidate,
                &endpoints,
                &new.profile,
                crate::selection::DeltaScope::Collection,
            )
        },
    )?;
    let (base_inputs, candidate_inputs) = projection(
        collection_inputs
            .as_ref()
            .map(|inputs| (&inputs.base, &inputs.candidate)),
        &old.declared_ids,
        &new.declared_ids,
    );
    let (composition, composed) = compose_sources(
        CompositionSources::new(value!({})),
        &manifest.sources,
        &|pair, source| {
            let digest = serde_json::to_value(source)
                .map_err(|error| error.to_string())
                .and_then(|value| wire::digest(&value));
            (pair, digest)
        },
        &|pair, source| {
            (
                pair,
                import_source(
                    root,
                    source,
                    manifest.collection_job.as_deref(),
                    config,
                    [
                        (base, &old, base_inputs),
                        (candidate, &new, candidate_inputs),
                    ],
                ),
            )
        },
        &|pair, part: Value| {
            let (pair, merged) = merge_composition_part(
                pair,
                part.get("base"),
                part.get("candidate"),
                &|pair: &Value, endpoint: CompositionEndpoint| pair.get(endpoint.name()).is_some(),
                &|mut pair: Value, endpoint: CompositionEndpoint, snapshot: &Value| {
                    pair[endpoint.name()] = snapshot.clone();
                    pair[endpoint.name()]["files"] = value!({});
                    pair
                },
                &|pair: &Value, endpoint: CompositionEndpoint, snapshot: &Value| {
                    pair[endpoint.name()]["environment"] == snapshot["environment"]
                },
                &|snapshot: &Value| {
                    snapshot["files"]
                        .as_object()
                        .ok_or_else(|| "snapshot files".to_string())
                        .map(|files| files.iter().map(|(id, file)| (id.as_str(), file)).collect())
                },
                &|pair: &Value, endpoint: CompositionEndpoint, id: &str, file: &Value| {
                    pair[endpoint.name()]["files"]
                        .get(id)
                        .map(|prior| prior == file)
                },
                &|mut pair: Value, endpoint: CompositionEndpoint, id: &str, file: &Value| {
                    pair[endpoint.name()]["files"][id] = file.clone();
                    pair
                },
            );
            let merged = merged.map_err(|error| match error {
                CompositionMergeError::Environment(endpoint) => format!(
                    "E_COMPOSE_ENVIRONMENT: {} conflicting originals",
                    endpoint.name()
                ),
                CompositionMergeError::Files(error) => error,
                CompositionMergeError::Conflict(endpoint, id) => format!(
                    "E_COMPOSE_CONFLICT: {} overlapping input {id}",
                    endpoint.name()
                ),
            });
            (pair, merged)
        },
    );
    composed?;
    let pair = composition.state;
    let originals = composition.originals;
    // verus-boundary 0a0a4fc0e3d1437c60adc4d57b8b63ac9e87655a454ea6433da2943fe347b859 Read required key presence from the composed JSON map for the verified coverage check.
    fn observe_inputs<'a>(
        pair: &Value,
        name: &str,
        required: &'a BTreeSet<String>,
    ) -> Vec<(&'a str, bool)> {
        required
            .iter()
            .map(|id| (id.as_str(), pair[name]["files"].get(id).is_some()))
            .collect()
    }
    let base_inputs = observe_inputs(&pair, "base", base_inputs);
    let candidate_inputs = observe_inputs(&pair, "candidate", candidate_inputs);
    require_composition_coverage(
        pair.get("base").is_some(),
        selected_input_coverage(Some(&base_inputs)),
        pair.get("candidate").is_some(),
        selected_input_coverage(Some(&candidate_inputs)),
    )
    .map_err(|(endpoint, gap)| {
        let name = endpoint.name();
        match gap {
            CoverageGap::Original => {
                format!("E_COMPOSE_COVERAGE: {name} missing endpoint original")
            }
            CoverageGap::Selection => format!("missing collection input endpoint {name}"),
            CoverageGap::Input(id) => format!("E_COMPOSE_COVERAGE: {name} missing input {id}"),
        }
    })?;
    deliver_composition(
        pair,
        |pair| publish(root, output, pair),
        |pair| {
            let mut blobs = custody::blobs(&pair["base"]);
            blobs.extend(custody::blobs(&pair["candidate"]));
            blobs.sort();
            blobs.dedup();
            root.dependencies(output, &blobs)
        },
        |pair| {
            let mut provenance = value!({"schema":"chrono-input-composition-result/v1","manifest":{"path":manifest_path,"sha256":sha256(&raw)},"base":base,"candidate":candidate,"config_path":config,"output":{"path":output,"sha256":sha256(&wire::canonical(pair)?)},"originals":originals,"completeness_proven":false});
            if let Some(job) = &manifest.collection_job {
                provenance["collection_job"] = value!(job);
            }
            publish(root, receipt, &provenance)?;
            Ok(provenance)
        },
        |provenance| {
            let mut dependencies = vec![output.to_owned(), manifest_path.to_owned()];
            dependencies.extend(
                provenance["originals"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .filter_map(|original| {
                        original["retained"]["path"].as_str().map(str::to_owned)
                    }),
            );
            root.dependencies(receipt, &dependencies)
        },
        |pair| Produced::new(root, receipt, pair),
    )
}
