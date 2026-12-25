// SPDX-License-Identifier: MPL-2.0
//! The fixed-timestep accumulator.
//!
//! This is the half of the crate with no prior service in a real game, so it is
//! tested harder than the interpolation it feeds: the spiral-of-death guard,
//! hostile inputs, and the invariant that no simulation time is invented.

use enaction_time::{DoubleBuffer, FixedStep};

const HZ: f64 = 60.0;
const DT: f64 = 1.0 / 60.0;

#[test]
fn a_short_frame_owes_no_steps_but_accumulates() {
    let mut clock = FixedStep::from_hz(HZ);
    assert_eq!(clock.advance(DT / 2.0), 0, "half a step is not a step");
    assert!(
        (clock.alpha() - 0.5).abs() < 1e-9,
        "but it must show as half-way: {}",
        clock.alpha()
    );
}

#[test]
fn an_exact_frame_owes_exactly_one_step() {
    let mut clock = FixedStep::from_hz(HZ);
    assert_eq!(clock.advance(DT), 1);
    assert!(
        clock.alpha() < 1e-9,
        "nothing left over, got {}",
        clock.alpha()
    );
}

#[test]
fn a_long_frame_owes_several_steps_and_keeps_the_remainder() {
    let mut clock = FixedStep::from_hz(HZ);
    // 55 ms at 60 Hz = 3.3 steps: 3 whole ones and 0.3 of the next.
    assert_eq!(clock.advance(0.055), 3);
    assert!(
        (clock.alpha() - 0.3).abs() < 1e-9,
        "expected ~0.3 left over, got {}",
        clock.alpha()
    );
}

#[test]
fn an_exactly_divisible_frame_leaves_no_remainder() {
    let mut clock = FixedStep::from_hz(HZ);
    // 50 ms is exactly 3 steps at 60 Hz — a boundary worth pinning, since it
    // is the case where alpha must be 0 rather than "very nearly 1".
    assert_eq!(clock.advance(0.050), 3);
    assert!(clock.alpha() < 1e-9, "got {}", clock.alpha());
}

#[test]
fn no_simulation_time_is_invented_or_lost() {
    // The core accounting invariant: over a long, irregular run the steps
    // actually taken plus the leftover must equal the real time fed in.
    let mut clock = FixedStep::from_hz(HZ);
    let frames = [
        0.016, 0.017, 0.0083, 0.0331, 0.011, 0.0166, 0.0009, 0.021, 0.014,
    ];

    let mut fed = 0.0;
    let mut steps: u64 = 0;
    for _ in 0..50 {
        for f in frames {
            fed += f;
            steps += u64::from(clock.advance(f));
            assert!(!clock.took_shortcut(), "no frame here should hit the cap");
        }
    }

    let consumed = steps as f64 * DT + clock.alpha() * DT;
    assert!(
        (consumed - fed).abs() < 1e-9,
        "accounting drifted: fed {fed}, consumed {consumed}"
    );
}

#[test]
fn alpha_stays_in_range_across_a_long_irregular_run() {
    let mut clock = FixedStep::from_hz(HZ);
    let mut t = 0.001_f64;
    for _ in 0..2000 {
        // A cheap deterministic jitter — no RNG dependency.
        t = (t * 7.0).rem_euclid(0.033) + 0.0005;
        clock.advance(t);
        let a = clock.alpha();
        assert!((0.0..=1.0).contains(&a), "alpha escaped: {a}");
    }
}

// ── the spiral-of-death guard ───────────────────────────────────────────────

#[test]
fn a_huge_stall_is_capped_rather_than_replayed() {
    let mut clock = FixedStep::from_hz(HZ);
    // Ten minutes of stall: 36,000 steps owed if we tried to catch up.
    let steps = clock.advance(600.0);
    assert_eq!(steps, 8, "must cap at DEFAULT_MAX_STEPS, got {steps}");
    assert!(clock.took_shortcut(), "and must say that it dropped time");
    assert!(
        clock.alpha() < 1.0,
        "the backlog must be discarded, not carried: alpha {}",
        clock.alpha()
    );
}

#[test]
fn the_cap_is_configurable() {
    let mut clock = FixedStep::from_hz(HZ).with_max_steps(2);
    assert_eq!(clock.advance(1.0), 2);
    assert!(clock.took_shortcut());
}

#[test]
fn took_shortcut_resets_on_the_next_healthy_frame() {
    let mut clock = FixedStep::from_hz(HZ);
    clock.advance(600.0);
    assert!(clock.took_shortcut());
    clock.advance(DT);
    assert!(
        !clock.took_shortcut(),
        "the flag must describe the last call only"
    );
}

#[test]
fn a_stall_does_not_starve_later_frames() {
    // The point of discarding: after a stall the clock must behave normally
    // again immediately, rather than owing a backlog for minutes.
    let mut clock = FixedStep::from_hz(HZ);
    clock.advance(600.0);
    for _ in 0..10 {
        assert_eq!(clock.advance(DT), 1, "should be back to one step per frame");
    }
}

// ── hostile input ───────────────────────────────────────────────────────────

#[test]
fn non_finite_and_negative_time_is_ignored() {
    let mut clock = FixedStep::from_hz(HZ);
    clock.advance(DT / 2.0);
    let before = clock.alpha();

    for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, -1.0, 0.0] {
        assert_eq!(clock.advance(bad), 0, "{bad} must owe no steps");
    }
    assert_eq!(
        clock.alpha(),
        before,
        "and must not disturb the accumulator"
    );
}

#[test]
fn a_nan_frame_does_not_poison_the_clock_permanently() {
    // A NaN added to the accumulator would make every later alpha NaN.
    let mut clock = FixedStep::from_hz(HZ);
    clock.advance(f64::NAN);
    assert_eq!(clock.advance(DT), 1);
    assert!(
        clock.alpha().is_finite(),
        "alpha went non-finite after a NaN frame"
    );
}

#[test]
fn reset_discards_the_partial_step() {
    let mut clock = FixedStep::from_hz(HZ);
    clock.advance(DT * 0.75);
    assert!(clock.alpha() > 0.5);
    clock.reset();
    assert_eq!(clock.alpha(), 0.0);
}

#[test]
#[should_panic(expected = "finite and positive")]
fn a_zero_rate_is_rejected() {
    let _ = FixedStep::from_hz(0.0);
}

#[test]
#[should_panic(expected = "finite and positive")]
fn a_nan_step_length_is_rejected() {
    let _ = FixedStep::from_seconds(f64::NAN);
}

#[test]
#[should_panic(expected = "at least 1")]
fn a_zero_step_cap_is_rejected() {
    let _ = FixedStep::from_hz(HZ).with_max_steps(0);
}

#[test]
fn rate_and_step_length_round_trip() {
    let clock = FixedStep::from_hz(HZ);
    assert!((clock.dt() - DT).abs() < 1e-12);
    assert!((clock.hz() - HZ).abs() < 1e-9);
}

// ── the two halves together ─────────────────────────────────────────────────

#[test]
fn driving_a_buffer_from_the_clock_never_leaves_the_interval() {
    // The integration the crate exists for: step the sim on whole steps, draw
    // between them, and never draw outside the two committed states.
    let mut clock = FixedStep::from_hz(HZ);
    let mut buf: DoubleBuffer<f64, 1> = DoubleBuffer::new();
    let mut x = 0.0_f64;
    buf.prime(&[x]);

    let mut frame = 0.004_f64;
    for _ in 0..500 {
        frame = (frame * 3.7).rem_euclid(0.040) + 0.001;
        for _ in 0..clock.advance(frame) {
            x += 1.0; // one unit of travel per simulation step
            buf.commit(&[x]);
        }
        let drawn = buf.sample(0, clock.alpha());
        let (lo, hi) = (buf.prev(0), buf.curr(0));
        assert!(
            (lo..=hi).contains(&drawn),
            "drew {drawn} outside [{lo}, {hi}]"
        );
    }
    assert!(x > 0.0, "the run must actually have stepped");
}

// Documented behaviour, pinned: the cap discards time, so the number of steps
// depends on how elapsed time is cut into frames once the cap fires. Below the
// cap it does not. The step is a power of two and every frame a whole number
// of steps, so the `f64` arithmetic here is exact. The same instances are
// checked against a model in verification/proofs/agda/FixedStep.agda.

/// One eighth of a second: exactly representable.
const TICK: f64 = 0.125;

fn total_steps(frames_in_ticks: &[u32]) -> (u32, bool) {
    let mut clock = FixedStep::from_seconds(TICK);
    let mut steps = 0;
    let mut any_shortcut = false;
    for &ticks in frames_in_ticks {
        steps += clock.advance(f64::from(ticks) * TICK);
        any_shortcut |= clock.took_shortcut();
    }
    (steps, any_shortcut)
}

#[test]
fn once_the_cap_fires_the_step_count_depends_on_the_frame_cut() {
    // Nine ticks of elapsed time either way, with the default cap of eight.
    assert_eq!(
        total_steps(&[9]),
        (8, true),
        "one long frame hits the cap and drops a step, and says so"
    );
    assert_eq!(
        total_steps(&[4, 5]),
        (9, false),
        "the same time in two frames runs every step"
    );
}

#[test]
fn below_the_cap_the_step_count_ignores_the_frame_cut() {
    // Seven ticks either way: the cap never fires.
    assert_eq!(total_steps(&[7]), (7, false));
    assert_eq!(total_steps(&[3, 4]), (7, false));
    assert_eq!(total_steps(&[1, 1, 1, 1, 1, 1, 1]), (7, false));
}

// ── what a replay must record ───────────────────────────────────────────────
//
// The engine has no frame-time recorder: traces and reductions are ordered by
// step index (`tick`), never by elapsed time. These tests pin the host
// contract that follows. A toy simulation is driven live through a long
// frame, then replayed two ways.

/// A toy step function: order-sensitive, so a lost or extra step shows.
fn toy_step(state: u64, input: u64) -> u64 {
    state
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(input)
}

/// Run live: per frame, `(elapsed ticks, input)`. Returns the final state and
/// the log a host should keep: per frame, `(steps run, input)`.
fn live_run(frames: &[(u32, u64)]) -> (u64, Vec<(u32, u64)>) {
    let mut clock = FixedStep::from_seconds(TICK);
    let mut state = 0;
    let mut log = Vec::new();
    for &(ticks, input) in frames {
        let steps = clock.advance(f64::from(ticks) * TICK);
        for _ in 0..steps {
            state = toy_step(state, input);
        }
        log.push((steps, input));
    }
    (state, log)
}

/// Replay from the step log alone: no clock, no elapsed time.
fn replay_from_step_log(log: &[(u32, u64)]) -> u64 {
    let mut state = 0;
    for &(steps, input) in log {
        for _ in 0..steps {
            state = toy_step(state, input);
        }
    }
    state
}

/// A run with one stalled frame of 11 ticks between two healthy ones.
const STALLED_RUN: [(u32, u64); 3] = [(3, 7), (11, 8), (2, 9)];

#[test]
fn a_replay_from_recorded_step_counts_reproduces_a_run_with_a_long_frame() {
    let (live, log) = live_run(&STALLED_RUN);
    assert_eq!(log, vec![(3, 7), (8, 8), (2, 9)], "the stall was capped");
    assert_eq!(replay_from_step_log(&log), live);
}

#[test]
fn a_replay_from_the_same_frame_times_reproduces_the_run() {
    // Feeding the identical frame sequence to a fresh clock is also sound:
    // the clock is a deterministic function of that sequence.
    let (live, log) = live_run(&STALLED_RUN);
    let (again, log_again) = live_run(&STALLED_RUN);
    assert_eq!((again, log_again), (live, log));
}

#[test]
fn a_replay_that_recuts_the_same_elapsed_time_does_not_reproduce_it() {
    // The same 16 ticks and the same inputs over the same spans of time, but
    // the stalled frame is delivered as 6 + 5 ticks. No frame hits the cap,
    // so all 16 steps run where the live run ran 13.
    let (live, log) = live_run(&STALLED_RUN);
    let recut = [(3, 7), (6, 8), (5, 8), (2, 9)];
    let (replayed, recut_log) = live_run(&recut);
    assert_eq!(log.iter().map(|&(s, _)| s).sum::<u32>(), 13);
    assert_eq!(recut_log.iter().map(|&(s, _)| s).sum::<u32>(), 16);
    assert_ne!(
        replayed, live,
        "elapsed time alone does not determine a run"
    );
}

// ── f64 rounding and the frame cut ──────────────────────────────────────────

#[test]
fn below_the_cap_f64_rounding_can_still_make_the_frame_cut_matter() {
    // 0.1 is not exactly representable; 0.25 and 0.5 are, and 0.25 + 0.25 is
    // exactly 0.5. Half a second in one frame runs five steps; in two frames
    // it runs four. The cap fires in neither run.
    assert_eq!((0.25_f64 + 0.25).to_bits(), 0.5_f64.to_bits());

    let mut whole = FixedStep::from_seconds(0.1);
    let mut whole_steps = whole.advance(0.5);
    assert!(!whole.took_shortcut());

    let mut split = FixedStep::from_seconds(0.1);
    let mut split_steps = split.advance(0.25);
    assert!(!split.took_shortcut());
    split_steps += split.advance(0.25);
    assert!(!split.took_shortcut());

    assert_eq!(whole_steps, 5);
    assert_eq!(split_steps, 4);
    // The split run has not lost the time: it sits a rounding error short of
    // the fifth step.
    assert!(split.alpha() > 0.999_999, "alpha {}", split.alpha());
    assert!(whole.alpha() < 1e-9, "alpha {}", whole.alpha());

    // The one-step difference persists while later frames keep both runs on
    // the same side of a step boundary.
    for _ in 0..10 {
        split_steps += split.advance(0.1);
        whole_steps += whole.advance(0.1);
    }
    assert_eq!(whole_steps, 15);
    assert_eq!(split_steps, 14);
}

/// Exact value of an `f64` in units of 2^-60. Panics if it is not a whole
/// number of such units.
fn exact(x: f64) -> i128 {
    let scaled = x * (1_u128 << 60) as f64; // exact: a power-of-two scaling
    assert_eq!(scaled.fract(), 0.0, "{x} is finer than 2^-60");
    scaled as i128
}

#[test]
fn over_a_long_cap_free_run_the_step_count_tracks_exact_arithmetic() {
    // An observation on fixed pseudo-random frames, not a guarantee: after
    // every one of 400,000 frames the f64 clock has run exactly the number of
    // steps that exact arithmetic on the same f64 inputs gives, and running
    // the frames in pairs gives the same count at every pair boundary.
    for dt in [1.0 / 60.0, 0.01, 1.0 / 144.0] {
        let grain = (1_u64 << 40) as f64;
        let span = (1.5 * dt * grain) as u64;
        let mut single = FixedStep::from_seconds(dt);
        let mut paired = FixedStep::from_seconds(dt);
        let (mut single_steps, mut paired_steps, mut total) = (0_i128, 0_i128, 0_i128);
        let mut held: Option<f64> = None;
        let mut x: u64 = 88_172_645_463_325_252;
        for _ in 0..400_000 {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            let frame = ((x >> 11) % span + 1) as f64 / grain;
            total += exact(frame);
            single_steps += i128::from(single.advance(frame));
            assert!(!single.took_shortcut());
            assert_eq!(single_steps, total / exact(dt), "dt {dt}");
            match held.take() {
                None => held = Some(frame),
                Some(first) => {
                    let both = first + frame;
                    assert_eq!(exact(both), exact(first) + exact(frame));
                    paired_steps += i128::from(paired.advance(both));
                    assert!(!paired.took_shortcut());
                    assert_eq!(paired_steps, single_steps, "dt {dt}");
                }
            }
        }
    }
}
