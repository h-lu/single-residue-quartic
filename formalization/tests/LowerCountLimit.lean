module

import SingleResidueQuartic.LowerCountLimit
import SingleResidueQuartic.LowerQuarticCycles
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open SingleResidueQuartic.Lower Filter
open scoped Topology

/-- The literal count in §5 has the claimed limit, including its integer floors
and maximum, on the full degree filter. -/
example : Tendsto (fun D : ℕ =>
    let b : ℝ := (⌊(D : ℝ) / 14⌋ : ℤ)
    ((((⌊b ^ 2 / 2⌋ : ℤ) : ℝ) - 1) *
      max 0 (((⌊b ^ 2 / (64 * Real.pi)⌋ : ℤ) : ℝ) - 1)) / (D : ℝ) ^ 4)
    atTop (𝓝 (1 / (128 * Real.pi * 14 ^ 4))) := by
  refine quarticCount_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop (28 : ℕ)] with D hD
  rw [quarticCount_eq_paper hD]

/-- The index type in the actual-cycle construction, not a new sequence. -/
example : Tendsto (fun D : ℕ => (Fintype.card (QuarticIndex D) : ℝ) / (D : ℝ) ^ 4)
    atTop (𝓝 (1 / (128 * Real.pi * 14 ^ 4))) := by
  simpa only [quarticIndex_card] using quarticCount_tendsto

/-- Natural subtraction saturates for small admissible degrees. -/
example : quarticCount 28 = 0 := by
  have hf : ⌊(4 : ℝ) / (64 * Real.pi)⌋₊ = 0 := by
    apply Nat.floor_eq_zero.mpr
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [Real.pi_gt_three]
  norm_num [quarticCount, phasesPerGap, hf]

/-- The count at nonmultiples of fourteen includes the same odd-square
rounding as at D=294, up to the next change of b. -/
example : quarticCount 295 = 219 ∧ quarticCount 307 = 219 := by
  have hp : 0 < 64 * Real.pi := by positivity
  have hf : ⌊(441 : ℝ) / (64 * Real.pi)⌋₊ = 2 :=
    (Nat.floor_eq_iff (by positivity)).mpr
      ⟨by norm_num; exact (le_div_iff₀ hp).mpr (by linarith [Real.pi_lt_d2]),
       by norm_num; exact (div_lt_iff₀ hp).mpr (by linarith [Real.pi_gt_three])⟩
  norm_num [quarticCount, phasesPerGap, hf]
