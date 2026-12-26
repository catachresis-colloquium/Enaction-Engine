-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
--
-- The fixed-step clock and how real time is cut into frames.
--
-- Model of crates/enaction-time/src/step.rs, `FixedStep::advance`
-- (lines 121-146), over natural-number ticks:
--
--   model                         source
--   suc d      (step length)      `dt`, positive by the assert at lines 88-91
--   suc m      (cap)              `max_steps`, at least 1 by line 107
--   acc                           `accumulator`
--   r ≡ 0 → (0 , acc)             lines 123-125 (non-positive input ignored)
--   a = acc + r                   line 126
--   q = a / suc d                 line 128 (floor of the quotient)
--   suc m ≤ᵇ q                    line 131 (cap test)
--   (suc m , a % suc d)           lines 132-133 and 141 (cap fires)
--   (q , a ∸ q * suc d)           lines 135 and 143 (cap does not fire)
--
-- Scope: time is exact here. The Rust uses f64; rounding, NaN and infinity
-- are not modelled, so nothing below bounds floating-point drift. The flag
-- `took_shortcut` is not modelled either.
--
-- Checked instances (by computation):
--   one-frame, two-frames, lost-default, lost
--
-- Checked theorems:
--   cut-dependent  the capped clock's step count is NOT a function of total
--                  elapsed time: two frame lists with the same sum give
--                  different counts.
--   conserved      one call in which the cap does not fire loses and invents
--                  no time: steps * dt + new accumulator ≡ old + frame.
--   run-nocap      a run in which the cap never fires, started with less than
--                  one step in the accumulator, runs (acc + total) / dt steps
--                  and leaves (acc + total) % dt.
--   cut-independent-nocap  hence two cap-free runs from zero over the same
--                  total time run the same number of steps.
--
-- A proposed tick clock (whole ticks, no cap; not shipped code):
--   runT-div       for every frame list, steps ≡ (acc + total) / dt and the
--                  accumulator ≡ (acc + total) % dt.
--   cut-independent-ticks  its step count depends only on the total.
--   conserved-ticks        steps * dt + accumulator ≡ total over a whole run.
--
-- These are statements about exact arithmetic. The f64 clock does not satisfy
-- cut independence even below the cap; see the test
-- `below_the_cap_f64_rounding_can_still_make_the_frame_cut_matter` in
-- crates/enaction-time/tests/step.rs.

module FixedStep where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _∸_; _≤ᵇ_; _<_; s≤s; z≤n)
open import Data.Nat.DivMod
  using (_/_; _%_; m≡m%n+[m/n]*n; [m+kn]%n≡m%n; m%n<n; m<n⇒m%n≡m; m<n⇒m/n≡0;
         m*n/n≡m; +-distrib-/-∣ʳ)
open import Data.Nat.Divisibility using (n∣m*n)
open import Data.Unit using (⊤)
open import Data.Nat.Properties using (+-comm; +-assoc; +-identityʳ; m+n∸n≡m)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong)

-- One call of `advance`: (steps returned , new accumulator).
advance : (d m acc r : ℕ) → ℕ × ℕ
advance d m acc zero    = 0 , acc
advance d m acc (suc r) =
  if suc m ≤ᵇ (acc + suc r) / suc d
  then (suc m , (acc + suc r) % suc d)
  else ((acc + suc r) / suc d , (acc + suc r) ∸ ((acc + suc r) / suc d) * suc d)

-- A run of frames from a given accumulator: (total steps , final accumulator).
run : (d m acc : ℕ) → List ℕ → ℕ × ℕ
run d m acc []       = 0 , acc
run d m acc (r ∷ rs) =
  let s  = advance d m acc r
      s′ = run d m (proj₂ s) rs
  in  proj₁ s + proj₁ s′ , proj₂ s′

steps : (d m : ℕ) → List ℕ → ℕ
steps d m rs = proj₁ (run d m 0 rs)

-- Total elapsed time of a frame list.
sum : List ℕ → ℕ
sum []       = 0
sum (r ∷ rs) = r + sum rs

-- The claim under test: equal total time gives equal step counts.
CutIndependent : Set
CutIndependent =
  ∀ d m (fs gs : List ℕ) → sum fs ≡ sum gs → steps d m fs ≡ steps d m gs

-- Smallest instance: step length 1, cap 1. One frame of 2 ticks runs 1 step;
-- two frames of 1 tick run 2 steps.
one-frame : steps 0 0 (2 ∷ []) ≡ 1
one-frame = refl

two-frames : steps 0 0 (1 ∷ 1 ∷ []) ≡ 2
two-frames = refl

cut-dependent : ¬ CutIndependent
cut-dependent h with h 0 0 (2 ∷ []) (1 ∷ 1 ∷ []) refl
... | ()

-- The same with the default cap of 8 and step length 1: one frame of 9 ticks
-- runs 8 steps, frames of 4 and 5 ticks run 9.
lost-default : (steps 0 7 (9 ∷ []) ≡ 8) × (steps 0 7 (4 ∷ 5 ∷ []) ≡ 9)
lost-default = refl , refl

-- When the cap does not fire, time is conserved exactly.
conserved : ∀ d m acc r →
  (suc m ≤ᵇ (acc + suc r) / suc d) ≡ false →
  proj₁ (advance d m acc (suc r)) * suc d + proj₂ (advance d m acc (suc r))
    ≡ acc + suc r
conserved d m acc r nocap rewrite nocap =
  trans (cong (q * n +_) rem) (trans (+-comm (q * n) (a % n)) (sym (m≡m%n+[m/n]*n a n)))
  where
    n = suc d
    a = acc + suc r
    q = a / n
    rem : a ∸ q * n ≡ a % n
    rem = trans (cong (_∸ q * n) (m≡m%n+[m/n]*n a n)) (m+n∸n≡m (a % n) (q * n))

-- When the cap fires, time can be lost: 1 step of length 1 plus an empty
-- accumulator accounts for 1 tick of the 2 supplied.
lost : proj₁ (advance 0 0 0 2) * 1 + proj₂ (advance 0 0 0 2) ≡ 1
lost = refl

------------------------------------------------------------------------
-- Arithmetic used twice below: running a/n steps now and dividing the
-- remainder plus later time S afterwards is the same as dividing a + S.

carry-div : ∀ a S d →
  (a / suc d + (a % suc d + S) / suc d ≡ (a + S) / suc d) ×
  ((a % suc d + S) % suc d ≡ (a + S) % suc d)
carry-div a S d =
    trans (+-comm q ((a % n + S) / n))
          (sym (trans (cong (_/ n) eq)
                      (trans (+-distrib-/-∣ʳ (a % n + S) (n∣m*n q))
                             (cong ((a % n + S) / n +_) (m*n/n≡m q n)))))
  , sym (trans (cong (_% n) eq) ([m+kn]%n≡m%n (a % n + S) q n))
  where
    n = suc d
    q = a / n
    eq : a + S ≡ (a % n + S) + q * n
    eq = trans (cong (_+ S) (m≡m%n+[m/n]*n a n))
        (trans (+-assoc (a % n) (q * n) S)
        (trans (cong (a % n +_) (+-comm (q * n) S))
               (sym (+-assoc (a % n) S (q * n)))))

------------------------------------------------------------------------
-- Runs in which the cap never fires.

-- The cap test is false at every frame of the run.
NoCap : (d m acc : ℕ) → List ℕ → Set
NoCap d m acc []           = ⊤
NoCap d m acc (zero ∷ rs)  = NoCap d m acc rs
NoCap d m acc (suc r ∷ rs) =
  ((suc m ≤ᵇ (acc + suc r) / suc d) ≡ false) × NoCap d m ((acc + suc r) % suc d) rs

-- Without the cap, one call is plain division with remainder.
advance-nocap : ∀ d m acc r →
  (suc m ≤ᵇ (acc + suc r) / suc d) ≡ false →
  advance d m acc (suc r) ≡ ((acc + suc r) / suc d , (acc + suc r) % suc d)
advance-nocap d m acc r nocap rewrite nocap =
  cong (a / n ,_)
    (trans (cong (_∸ (a / n) * n) (m≡m%n+[m/n]*n a n)) (m+n∸n≡m (a % n) ((a / n) * n)))
  where
    n = suc d
    a = acc + suc r

-- Without the cap, a run from a sub-step accumulator is division of the
-- total: no step lost, none extra, whatever the frames.
run-nocap : ∀ d m acc rs → acc < suc d → NoCap d m acc rs →
  (proj₁ (run d m acc rs) ≡ (acc + sum rs) / suc d) ×
  (proj₂ (run d m acc rs) ≡ (acc + sum rs) % suc d)
run-nocap d m acc [] acc<n _ rewrite +-identityʳ acc =
  sym (m<n⇒m/n≡0 acc<n) , sym (m<n⇒m%n≡m acc<n)
run-nocap d m acc (zero ∷ rs) acc<n nc = run-nocap d m acc rs acc<n nc
run-nocap d m acc (suc r ∷ rs) acc<n (nocap , nc)
  rewrite advance-nocap d m acc r nocap =
    trans (cong (a / n +_) (proj₁ ih)) (proj₁ cd)
  , trans (proj₂ ih) (proj₂ cd)
  where
    n = suc d
    a = acc + suc r
    ih = run-nocap d m (a % n) rs (m%n<n a n) nc
    cd : (a / n + (a % n + sum rs) / n ≡ (acc + suc (r + sum rs)) / n) ×
         ((a % n + sum rs) % n ≡ (acc + suc (r + sum rs)) % n)
    cd rewrite sym (+-assoc acc (suc r) (sum rs)) = carry-div a (sum rs) d

-- So two cap-free runs over the same total time run the same number of steps.
cut-independent-nocap : ∀ d m (fs gs : List ℕ) →
  NoCap d m 0 fs → NoCap d m 0 gs → sum fs ≡ sum gs → steps d m fs ≡ steps d m gs
cut-independent-nocap d m fs gs nf ng eq =
  trans (proj₁ (run-nocap d m 0 fs (s≤s z≤n) nf))
        (trans (cong (_/ suc d) eq) (sym (proj₁ (run-nocap d m 0 gs (s≤s z≤n) ng))))

------------------------------------------------------------------------
-- A tick clock: the same accumulator over whole ticks with no cap. This is a
-- proposal, not shipped code; nothing in the crate implements it yet.

advanceT : (d acc r : ℕ) → ℕ × ℕ
advanceT d acc r = (acc + r) / suc d , (acc + r) % suc d

runT : (d acc : ℕ) → List ℕ → ℕ × ℕ
runT d acc []       = 0 , acc
runT d acc (r ∷ rs) =
  let s  = advanceT d acc r
      s′ = runT d (proj₂ s) rs
  in  proj₁ s + proj₁ s′ , proj₂ s′

-- For every frame list, from a sub-step accumulator: steps run are the total
-- divided by the step length, and the accumulator is the remainder.
runT-div : ∀ d acc rs → acc < suc d →
  (proj₁ (runT d acc rs) ≡ (acc + sum rs) / suc d) ×
  (proj₂ (runT d acc rs) ≡ (acc + sum rs) % suc d)
runT-div d acc [] acc<n rewrite +-identityʳ acc =
  sym (m<n⇒m/n≡0 acc<n) , sym (m<n⇒m%n≡m acc<n)
runT-div d acc (r ∷ rs) acc<n rewrite sym (+-assoc acc r (sum rs)) =
    trans (cong (a / n +_) (proj₁ ih)) (proj₁ cd)
  , trans (proj₂ ih) (proj₂ cd)
  where
    n = suc d
    a = acc + r
    ih = runT-div d (a % n) rs (m%n<n a n)
    cd = carry-div a (sum rs) d

-- The tick clock's step count depends only on total elapsed ticks.
cut-independent-ticks : ∀ d (fs gs : List ℕ) →
  sum fs ≡ sum gs → proj₁ (runT d 0 fs) ≡ proj₁ (runT d 0 gs)
cut-independent-ticks d fs gs eq =
  trans (proj₁ (runT-div d 0 fs (s≤s z≤n)))
        (trans (cong (_/ suc d) eq) (sym (proj₁ (runT-div d 0 gs (s≤s z≤n)))))

-- The tick clock neither loses nor invents time over a whole run.
conserved-ticks : ∀ d (fs : List ℕ) →
  proj₁ (runT d 0 fs) * suc d + proj₂ (runT d 0 fs) ≡ sum fs
conserved-ticks d fs
  rewrite proj₁ (runT-div d 0 fs (s≤s z≤n)) | proj₂ (runT-div d 0 fs (s≤s z≤n)) =
  trans (+-comm ((sum fs / suc d) * suc d) (sum fs % suc d))
        (sym (m≡m%n+[m/n]*n (sum fs) (suc d)))
