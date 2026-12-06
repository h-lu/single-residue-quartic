module

public import SingleResidueQuartic.LowerCrossings
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The leading coefficient of the frozen construction count

The count used to index the actual cycles is a natural number. We first
identify it with the ordinary integer floors and the maximum in §5,
then take the real ratio along all natural degrees.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace SingleResidueQuartic.Lower

/-- The literal §5 expression, on the domain of the construction.
The first subtraction is nontruncating there, whereas the second implements
the maximum with zero. -/
theorem quarticCount_eq_paper {D : ℕ} (hD : 28 ≤ D) :
    let b : ℝ := (⌊(D : ℝ) / 14⌋ : ℤ)
    (quarticCount D : ℝ) =
      (((⌊b ^ 2 / 2⌋ : ℤ) : ℝ) - 1) *
        max 0 (((⌊b ^ 2 / (64 * Real.pi)⌋ : ℤ) : ℝ) - 1) := by
  let b := D / 14
  let m := b ^ 2
  have hb_floor : ((⌊(D : ℝ) / 14⌋ : ℤ) : ℝ) = (b : ℝ) := by
    rw [← natCast_floor_eq_intCast_floor (by positivity : 0 ≤ (D : ℝ) / 14)]
    exact_mod_cast Nat.floor_div_eq_div (K := ℝ) D 14
  have hn_floor : ((⌊(b : ℝ) ^ 2 / 2⌋ : ℤ) : ℝ) = (m / 2 : ℕ) := by
    rw [← natCast_floor_eq_intCast_floor (by positivity : 0 ≤ (b : ℝ) ^ 2 / 2),
      ← Nat.cast_pow]
    exact_mod_cast Nat.floor_div_eq_div (K := ℝ) m 2
  have hp_floor : ((⌊(b : ℝ) ^ 2 / (64 * Real.pi)⌋ : ℤ) : ℝ) =
      (⌊(m : ℝ) / (64 * Real.pi)⌋₊ : ℝ) := by
    rw [← natCast_floor_eq_intCast_floor (by positivity :
      0 ≤ (b : ℝ) ^ 2 / (64 * Real.pi)), ← Nat.cast_pow]
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hm : 4 ≤ m := pow_le_pow_left' hb 2
  have hn : 1 ≤ m / 2 := by omega
  dsimp only
  rw [hb_floor, hn_floor, hp_floor]
  let k := ⌊(m : ℝ) / (64 * Real.pi)⌋₊
  change (((m / 2 - 1) * (k - 1) : ℕ) : ℝ) =
    ((m / 2 : ℕ) - (1 : ℝ)) * max 0 ((k : ℝ) - 1)
  rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
  congr 1
  by_cases hk : 1 ≤ k
  · rw [Nat.cast_sub hk, Nat.cast_one, max_eq_right]
    exact sub_nonneg.mpr (by exact_mod_cast hk)
  · have hz : k = 0 := by omega
    simp [hz]

/-- Subtracting one from a natural floor changes the normalized limit by
only a vanishing term. Positivity of the scale ensures that the subtraction
is ordinary real subtraction eventually. -/
private theorem tendsto_shifted_floor_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => ((⌊a * (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 a) := by
  have hfloor : Tendsto (fun n : ℕ => (⌊a * (n : ℝ)⌋₊ : ℝ) / (n : ℝ))
      atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  have h := hfloor.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_nat_floor_mul_atTop a ha).eventually_ge_atTop 1] with n hn
  rw [Nat.cast_sub hn, Nat.cast_one, sub_div]

/-- The precise limit in §5 for the same count as `quarticIndex_card`
and `exists_frozen_quartic_cycles`. The filter is on all natural degrees,
not on multiples of fourteen. No other count or extremum is substituted. -/
theorem quarticCount_tendsto :
    Tendsto (fun D : ℕ => (quarticCount D : ℝ) / (D : ℝ) ^ 4)
      atTop (𝓝 (1 / (128 * Real.pi * 14 ^ 4))) := by
  have hb : Tendsto (fun D : ℕ => ((D / 14 : ℕ) : ℝ) / (D : ℝ))
      atTop (𝓝 (1 / 14 : ℝ)) := by
    have h := (tendsto_nat_floor_mul_div_atTop (a := (1 / 14 : ℝ))
      (by norm_num)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, one_div_mul_eq_div, Nat.floor_div_ofNat,
      Nat.floor_natCast] using h
  let m := fun D : ℕ => (D / 14) ^ 2
  have hm : Tendsto m atTop atTop :=
    (Nat.tendsto_div_const_atTop (by decide : (14 : ℕ) ≠ 0)).atTop_pow₀ (by decide)
  have hn : Tendsto (fun n : ℕ => ((n / 2 - 1 : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [one_div_mul_eq_div, Nat.floor_div_ofNat, Nat.floor_natCast]
      using tendsto_shifted_floor_ratio (a := 1 / 2) (by norm_num)
  have hp : Tendsto (fun n : ℕ => (phasesPerGap n : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / (64 * Real.pi))) := by
    simpa only [phasesPerGap, one_div_mul_eq_div]
      using tendsto_shifted_floor_ratio (a := 1 / (64 * Real.pi)) (by positivity)
  -- Normalize the two count factors by m = b², then multiply by (b/D)^4.
  have h := ((hn.comp hm).mul (hp.comp hm)).mul (hb.pow 4)
  have hK : (1 / 2 : ℝ) * (1 / (64 * Real.pi)) * (1 / 14) ^ 4 =
      1 / (128 * Real.pi * 14 ^ 4) := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hK] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (28 : ℕ)] with D hD
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : ((D / 14 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Function.comp_apply, m, quarticCount, Nat.cast_mul, Nat.cast_pow]
  field_simp [hD0, hb0]

end SingleResidueQuartic.Lower
