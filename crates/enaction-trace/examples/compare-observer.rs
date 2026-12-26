// SPDX-License-Identifier: MPL-2.0
//! Compare two JSON [Trace, [[Subject, Prior], ...]] recordings.
use enaction_trace::{Perspective, Prior, Subject, Trace, observer::compare_observer};
use std::{env, fs, process::ExitCode};

type Recording = (Trace, Vec<(Subject, Prior)>);

fn read(path: &str) -> Result<Recording, String> {
    let bytes = fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    serde_json::from_slice(&bytes).map_err(|e| format!("{path}: {e}"))
}

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [mode, left, right, observer, rest @ ..] = args.as_slice() else {
        return Err("usage: compare-observer same|different LEFT RIGHT HOLDER ... BEARER".into());
    };
    let who = Perspective(std::iter::once(observer).chain(rest).cloned().collect());
    let (a, p) = read(left)?;
    let (b, q) = read(right)?;
    let result = compare_observer((&a, &p), (&b, &q), &who)?;
    let ok = match mode.as_str() {
        "same" => !result.evidence_changed && !result.beliefs_changed,
        "different" => result.tracks_change,
        _ => return Err("expected same or different".into()),
    };
    if !ok {
        return Err(format!(
            "unexpected observer result for {who:?}: {result:?}"
        ));
    }
    println!("{who:?} {mode}: {result:?}");
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("compare-observer: {message}");
            ExitCode::FAILURE
        }
    }
}
