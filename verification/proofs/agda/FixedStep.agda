-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
--
-- The fixed-step clock and how real time is cut into frames.
--
-- Model of crates/enaction-time/src/step.rs, `FixedStep::advance`
-- (lines 110-135), over natural-number ticks:
--
--   model                         source
--   suc d      (step length)      `dt`, positive by the assert at lines 77-80
--   suc m      (cap)              `max_steps`, at least 1 by line 96
--   acc                           `accumulator`
--   r ≡ 0 → (0 , acc)             lines 112-114 (non-positive input ignored)
--   a = acc + r                   line 115
--   q = a / suc d                 line 117 (floor of the quotient)
--   suc m ≤ᵇ q                    line 120 (cap test)
--   (suc m , a % suc d)           lines 121-122 and 130 (cap fires)
--   (q , a ∸ q * suc d)           lines 124 and 132 (cap does not fire)
--
-- Scope: time is exact here. The Rust uses f64; rounding, NaN and infinity
-- are not modelled, so nothing below bounds floating-point drift. The flag
-- `took_shortcut` is not modelled either.
--
-- Checked results:
--   cut-dependent  the step count is NOT a function of total elapsed time:
--                  two frame lists with the same sum give different counts.
--   lost-default   the same with the default cap of 8 (line 52).
--   conserved      when the cap does not fire, no time is lost or invented:
--                  steps * dt + new accumulator ≡ old accumulator + frame.
--   lost           an instance where the cap fires and time is lost.
--   run-nocap      a run in which the cap never fires, started with less than
--                  one step in the accumulator, runs (acc + total) / dt steps
--                  and leaves (acc + total) % dt.
--   cut-independent-nocap  hence two cap-free runs from zero over the same
--                  total time run the same number of steps.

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
    trans (cong (q +_) (proj₁ ih))
          (trans (+-comm q ((a % n + S) / n))
                 (sym (trans (cong (_/ n) eq)
                             (trans (+-distrib-/-∣ʳ (a % n + S) (n∣m*n q))
                                    (cong ((a % n + S) / n +_) (m*n/n≡m q n))))))
  , trans (proj₂ ih) (sym (trans (cong (_% n) eq) ([m+kn]%n≡m%n (a % n + S) q n)))
  where
    n = suc d
    a = acc + suc r
    q = a / n
    S = sum rs
    ih = run-nocap d m (a % n) rs (m%n<n a n) nc
    eq : acc + (suc r + S) ≡ (a % n + S) + q * n
    eq = trans (sym (+-assoc acc (suc r) S))
        (trans (cong (_+ S) (m≡m%n+[m/n]*n a n))
        (trans (+-assoc (a % n) (q * n) S)
        (trans (cong (a % n +_) (+-comm (q * n) S))
               (sym (+-assoc (a % n) S (q * n))))))

-- So two cap-free runs over the same total time run the same number of steps.
cut-independent-nocap : ∀ d m (fs gs : List ℕ) →
  NoCap d m 0 fs → NoCap d m 0 gs → sum fs ≡ sum gs → steps d m fs ≡ steps d m gs
cut-independent-nocap d m fs gs nf ng eq =
  trans (proj₁ (run-nocap d m 0 fs (s≤s z≤n) nf))
        (trans (cong (_/ suc d) eq) (sym (proj₁ (run-nocap d m 0 gs (s≤s z≤n) ng))))
