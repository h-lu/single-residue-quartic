module

import SingleResidueQuartic.LowerMilestone
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open SingleResidueQuartic.Lower
open scoped Polynomial

example : radius 2 0 = 1/16 ∧ radius 2 1 = 1 ∧
    asymmetry 0 = -(1/32) ∧ asymmetry 1 = 1/32 := by
  norm_num [radius, asymmetry]

/-- Pole-cleared values at the center and at the outer positive pole. The
second value tests the sign and the factor in the actual numerator. -/
example : (denominator 2).eval 0 = 1/256 ∧
    (numerator 2).eval 0 = -(1/64) ∧ (numerator 2).eval 1 = 8415/4096 := by
  have h : Finset.range 2 = {0, 1} := by decide
  have he : ({0, 1} : Finset ℕ).erase 1 = {0} := by decide
  norm_num [denominator, numerator, h, he, pairFactor, radius, asymmetry]

private theorem phases441 : phasesPerGap 441 = 1 := by
  have hp : 0 < 64 * Real.pi := by positivity
  have hl := (le_div_iff₀ hp).mpr (show (2 : ℝ) * (64 * Real.pi) ≤ 441 by
    linarith [Real.pi_lt_d2])
  have hu := (div_lt_iff₀ hp).mpr (show (441 : ℝ) < 3 * (64 * Real.pi) by
    linarith [Real.pi_gt_three])
  have hf : ⌊(441 : ℝ) / (64 * Real.pi)⌋₊ = 2 :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by exact_mod_cast hl, hu.trans_eq (by norm_num)⟩
  rw [phasesPerGap, Nat.cast_ofNat, hf]

example : quarticCount 294 = 219 := by
  norm_num [quarticCount, phases441]

/-- This nonempty instance is a simple zero of the circle residue as a function
of the actual pencil parameter. It is not an example of a hyperbolic cycle. -/
example : ∃ W : FrozenCircleWitness 220 441, ∃ i : CrossingIndex 220 441,
    W.parameters i ∈ interior W.branch.parameters ∧
      (rationalPhase W.phase * circleMarkedResidue 220 441 W.radius (W.parameters i)).re = 0 ∧
      deriv (fun t => (rationalPhase W.phase * circleMarkedResidue 220 441 W.radius t).re)
        (W.parameters i) ≠ 0 := by
  obtain ⟨W⟩ := exists_frozen_circle_witness (n := 220) (N := 441) (by decide) (by decide)
  let i : CrossingIndex 220 441 := (⟨0, by decide⟩, ⟨0, by rw [phases441]; decide⟩)
  exact ⟨W, i, W.simpleZeros i⟩
