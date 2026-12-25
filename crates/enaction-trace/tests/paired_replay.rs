// SPDX-License-Identifier: MPL-2.0
use enaction_trace::observer::compare_observer;
use enaction_trace::{
    BeliefStore, Domain, Mass, Perspective, Revision, Subject, Trace, TraceEvent, Trope, TropeId,
};

fn observer() -> Perspective {
    Perspective(vec!["reader".into()])
}

fn scene(value: i32, visible: bool) -> (Trace, BeliefStore) {
    let subject = Subject {
        kind: "position".into(),
        about: Some("piece".into()),
    };
    let mut trace = Trace {
        tropes: vec![Trope {
            id: TropeId(1),
            holders: vec![],
            bearer: "world".into(),
            kind: subject.kind.clone(),
            about: subject.about.clone(),
            domain: Domain::Mechanical,
        }],
        events: vec![TraceEvent {
            id: 1,
            tick: 1,
            trope: TropeId(1),
            value_milli: 0,
            confidence: None,
            revision: Revision::Assert,
            caused_by: vec![],
        }],
    };
    let mut store = BeliefStore::new();
    store
        .register_baseline(&trace, subject.clone(), TropeId(1))
        .unwrap();
    trace.events.push(TraceEvent {
        id: 2,
        tick: 2,
        value_milli: value,
        ..trace.events[0].clone()
    });
    let (answer, cause) = if visible { (value, 2) } else { (0, 1) };
    store
        .assert_belief(
            &mut trace,
            &observer(),
            &subject,
            3,
            answer,
            Mass::new(9000).unwrap(),
            vec![cause],
        )
        .unwrap();
    (trace, store)
}

#[test]
fn unseen_changes_and_observed_changes_are_distinct() {
    for visible in [true, false] {
        let (a, store) = scene(1000, visible);
        let (b, _) = scene(-1000, visible);
        let p: Vec<_> = store.baseline().map(|(s, p)| (s.clone(), *p)).collect();
        let result = compare_observer((&a, &p), (&b, &p), &observer()).unwrap();
        assert_eq!(result.changed_event, 2);
        assert_eq!(result.evidence_changed, visible);
        assert_eq!(result.beliefs_changed, visible);
        assert_eq!(result.tracks_change, visible);
    }
}

#[test]
fn a_shared_answer_can_still_disclose_a_changed_cause() {
    let (a, store) = scene(1000, true);
    let mut b = a.clone();
    b.events[1].value_milli = -1000;
    let p: Vec<_> = store.baseline().map(|(s, p)| (s.clone(), *p)).collect();
    let result = compare_observer((&a, &p), (&b, &p), &observer()).unwrap();
    assert!(result.evidence_changed);
    assert!(!result.beliefs_changed);
    assert!(!result.tracks_change);
}

#[test]
fn refuse_unobserved_paths_corrupt_priors_and_uncontrolled_pairs() {
    let (a, store) = scene(1000, false);
    let (mut b, _) = scene(-1000, false);
    let mut p: Vec<_> = store.baseline().map(|(s, p)| (s.clone(), *p)).collect();
    let absent = Perspective(vec!["other".into(), "reader".into()]);
    assert!(compare_observer((&a, &p), (&b, &p), &absent).is_err());
    assert!(compare_observer((&a, &p), (&a, &p), &observer()).is_err());
    p[0].1.value_milli = 50;
    assert!(compare_observer((&a, &p), (&b, &p), &observer()).is_err());
    p[0].1.value_milli = 0;
    b.events[1].caused_by = vec![1];
    assert!(compare_observer((&a, &p), (&b, &p), &observer()).is_err());
}
