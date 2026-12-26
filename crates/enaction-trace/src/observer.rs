// SPDX-License-Identifier: MPL-2.0
//! Offline paired replay for store-managed traces. The caller supplies two
//! runs with a single changed world value and a perspective to inspect.
//! Evidence includes transitive causes, so even a short-lived disclosure
//! erased by a later update is visible to the comparison. This checks one
//! recorded pair, not the host's perception rules or every possible run.

use crate::{BeliefStore, Domain, Perspective, Prior, Revision, Subject, Trace, TraceEvent};
use std::collections::{BTreeMap, BTreeSet};

/// A trace together with the frozen baseline captured by its host.
pub type Replay<'a> = (&'a Trace, &'a [(Subject, Prior)]);

#[derive(Debug, PartialEq, Eq)]
pub struct Comparison {
    pub changed_event: u64,
    /// Events on the exact path, including all their supporting causes.
    pub evidence_changed: bool,
    /// Any final answer (including confidence and source) has changed.
    pub beliefs_changed: bool,
    /// Both runs include the changed event in this path's evidence and
    /// the path's final value for that subject tracks the respective world.
    pub tracks_change: bool,
}

struct Run<'a> {
    store: BeliefStore,
    world: Vec<&'a TraceEvent>,
    evidence: BTreeMap<u64, &'a TraceEvent>,
}

fn inspect<'a>((trace, priors): Replay<'a>, who: &Perspective) -> Result<Run<'a>, String> {
    trace.validate().map_err(|e| e.join("; "))?;
    trace.validate_belief_contract().map_err(|e| e.join("; "))?;
    if !trace.is_canonically_ordered() {
        return Err("expected canonical event order".into());
    }
    let tropes: BTreeMap<_, _> = trace.tropes.iter().map(|t| (t.id, t)).collect();
    let events: BTreeMap<_, _> = trace.events.iter().map(|e| (e.id, e)).collect();
    let mut subjects = BTreeSet::new();
    for (s, p) in priors {
        let e = events.get(&p.source).ok_or("missing prior source")?;
        let t = tropes[&e.trope];
        if !subjects.insert(s)
            || e.trope != p.trope
            || e.value_milli != p.value_milli
            || e.revision != Revision::Assert
            || t.domain != Domain::Mechanical
            || t.kind != s.kind
            || t.about != s.about
        {
            return Err("duplicate subject or inconsistent frozen prior".into());
        }
    }

    let mut world = Vec::new();
    let mut pending = Vec::new();
    for e in &trace.events {
        let t = tropes[&e.trope];
        if t.domain != Domain::Epistemic {
            world.push(e);
        } else if t.holders == who.holders() && Some(t.bearer.as_str()) == who.bearer() {
            if !subjects.contains(&Subject {
                kind: t.kind.clone(),
                about: t.about.clone(),
            }) {
                return Err("observer has an unregistered subject".into());
            }
            pending.push(e.id);
        }
    }
    if pending.is_empty() {
        return Err("no evidence for that exact perspective".into());
    }
    let mut evidence = BTreeMap::new();
    while let Some(id) = pending.pop() {
        let event = events[&id]; // validate() checked every cause
        if evidence.insert(id, event).is_none() {
            pending.extend(&event.caused_by);
        }
    }
    Ok(Run {
        store: BeliefStore::rebuild(trace, priors),
        world,
        evidence,
    })
}

/// Compare one exact perspective. A nested ascription is a distinct path.
///
/// # Errors
/// Reject malformed replays, observers without evidence, different registries
/// or priors, and pairs without exactly one aligned, live mechanical change.
pub fn compare_observer(
    left: Replay<'_>,
    right: Replay<'_>,
    who: &Perspective,
) -> Result<Comparison, String> {
    if left.1 != right.1 || left.0.tropes != right.0.tropes {
        return Err("the runs require identical declarations and frozen priors".into());
    }
    let a = inspect(left, who)?;
    let b = inspect(right, who)?;
    if a.world.len() != b.world.len() {
        return Err("world event counts differ".into());
    }
    let mut change = None;
    for (&x, &y) in a.world.iter().zip(&b.world) {
        if x == y {
            continue;
        }
        let mut aligned = x.clone();
        aligned.value_milli = y.value_milli;
        if &aligned != y || x.revision != Revision::Assert || change.is_some() {
            return Err("expected one world value change at the same event".into());
        }
        change = Some((x, y));
    }
    let (x, y) = change.ok_or("no world change")?;
    let (subject, _) = left
        .1
        .iter()
        .find(|(_, p)| p.trope == x.trope)
        .ok_or("world change lacks a registered mechanical subject")?;
    if left.0.held_value(x.trope) != Some(x.value_milli)
        || right.0.held_value(y.trope) != Some(y.value_milli)
    {
        return Err("the world change must still be live".into());
    }

    let read_a = |s| a.store.belief(left.0, who, s);
    let read_b = |s| b.store.belief(right.0, who, s);
    Ok(Comparison {
        changed_event: x.id,
        evidence_changed: a.evidence != b.evidence,
        beliefs_changed: left.1.iter().any(|(s, _)| read_a(s) != read_b(s)),
        tracks_change: a.evidence.contains_key(&x.id)
            && b.evidence.contains_key(&y.id)
            && read_a(subject)
                .is_some_and(|v| v.source.is_some() && v.value_milli == x.value_milli)
            && read_b(subject)
                .is_some_and(|v| v.source.is_some() && v.value_milli == y.value_milli),
    })
}
