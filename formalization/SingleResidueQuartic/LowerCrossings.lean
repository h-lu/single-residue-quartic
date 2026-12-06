module

public import SingleResidueQuartic.LowerBranch
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting the phase levels on the exact branch

The height intervals are disjoint. Each contains one distinct point for each
selected phase level, and the exact affine parameter is injective on their union.
This first count does not assert that the readout zeros have nonzero derivatives.
-/

@[expose] public noncomputable section

open Set
open scoped Topology

namespace SingleResidueQuartic.Lower

/-- The second factor in (4.1), with natural subtraction implementing `max(0, ·)`. -/
def phasesPerGap (N : ℕ) : ℕ := ⌊(N : ℝ) / (64 * Real.pi)⌋₊ - 1

/-- A pair of a pole gap and a phase level in that gap. -/
abbrev CrossingIndex (n N : ℕ) := Fin (n - 1) × Fin (phasesPerGap N)

/-- The frozen `L(D)` counting expression. -/
def quarticCount (D : ℕ) : ℕ := ((D / 14)^2 / 2 - 1) * phasesPerGap ((D / 14)^2)

private def phaseLevel (lo : ℝ) (k : ℕ) : ℝ :=
  Real.pi / 2 + ((⌊(lo - Real.pi / 2) / Real.pi⌋ + 1 + (k : ℤ) : ℤ) : ℝ) * Real.pi

private theorem phaseLevel_mem {N : ℕ} {lo hi : ℝ} (h : (N : ℝ) / 64 < hi - lo) {k : ℕ}
    (hk : k < phasesPerGap N) : phaseLevel lo k ∈ Ioo lo hi := by
  have hπ := Real.pi_pos
  let a := (lo - Real.pi / 2) / Real.pi
  have hf := (le_div_iff₀ hπ).mp (Int.floor_le a)
  have hg := (div_lt_iff₀ hπ).mp (Int.lt_floor_add_one a)
  have he : (phasesPerGap N : ℝ) * Real.pi ≤ (N : ℝ) / 64 := by
    have hn : (phasesPerGap N : ℝ) ≤ ((⌊(N : ℝ) / (64 * Real.pi)⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le _ 1
    have hm := hn.trans (Nat.floor_le (by positivity : (0 : ℝ) ≤ (N : ℝ) / (64 * Real.pi)))
    have ha := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * Real.pi)).mp hm
    linarith
  have hk' : (k : ℝ) + 1 ≤ phasesPerGap N := by exact_mod_cast Nat.succ_le_of_lt hk
  have hk₀ : 0 ≤ (k : ℝ) * Real.pi := by positivity
  have hkπ := mul_le_mul_of_nonneg_right hk' hπ.le
  dsimp only [a] at hf hg
  constructor <;> simp only [phaseLevel, Int.cast_add, Int.cast_one, Int.cast_natCast] <;> linarith

private theorem phaseLevel_strictMono (lo : ℝ) : StrictMono (phaseLevel lo) := by
  intro k l h
  have hk : (k : ℝ) < l := by exact_mod_cast h
  simp only [phaseLevel, Int.cast_add, Int.cast_one, Int.cast_natCast]
  nlinarith [mul_pos (sub_pos.mpr hk) Real.pi_pos]

private theorem cos_phaseLevel (lo : ℝ) (k : ℕ) : Real.cos (phaseLevel lo k) = 0 := by
  rw [phaseLevel, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]

/-- Polar identity for the readout, without having to choose an argument of `a^N`. -/
theorem readout_eq_cos (μ a : ℂ) (N : ℕ) : (μ * a ^ N).re =
    ‖μ‖ * ‖a‖ ^ N * Real.cos ((N : ℝ) * a.arg + μ.arg) := by
  have hμ := Complex.norm_mul_exp_arg_mul_I μ
  have ha := Complex.norm_mul_exp_arg_mul_I a
  have key : μ * a^N = (‖μ‖ : ℂ) * (‖a‖ : ℂ)^N *
      Complex.exp ((((N : ℝ) * a.arg + μ.arg : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
      add_mul, Complex.exp_add, mul_assoc (N : ℂ), Complex.exp_nat_mul]
    conv_lhs => rw [← hμ, ← ha, mul_pow]
    ring
  rw [key, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

/-- The unreduced affine phase, in height coordinates. -/
def HeightBranch.phase {n : ℕ} (B : HeightBranch n) (N : ℕ) (μ : ℂ) (y : ℝ) : ℝ :=
  (N : ℝ) * (B.point y).arg + μ.arg

theorem HeightBranch.continuous_phase {n : ℕ} (B : HeightBranch n) (N : ℕ) (μ : ℂ) :
    ContinuousOn (B.phase N μ) (heightBand n) := by
  have hU := Real.continuous_arctan.comp_continuousOn B.continuous_offset
  have h : ContinuousOn (fun y => Real.pi / 2 - Real.arctan (B.offset y)) (heightBand n) :=
    continuousOn_const.sub hU
  have ha : ContinuousOn (fun y => (B.point y).arg) (heightBand n) :=
    h.congr (fun y hy => B.point_arg ((poleHeight_pos n 0).trans_le hy.1))
  exact (continuousOn_const.mul ha).add continuousOn_const

/-- For every gap, every phase level fits strictly between the two sample
values. Thus endpoint coincidences cannot turn two selected points into one. -/
theorem HeightBranch.exists_height_crossings {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n)
    (N : ℕ) (hN : 1 ≤ N) (μ : ℂ) :
    ∃ y : CrossingIndex n N → ℝ, Function.Injective (B.parameter ∘ y) ∧
      ∀ i, y i ∈ Ioo (poleHeight n i.1) (poleHeight n (i.1 + 1)) ∧
        (μ * B.point (y i)^N).re = 0 := by
  classical
  let F := B.phase N μ
  let lo (j : ℕ) := min (F (poleHeight n j)) (F (poleHeight n (j + 1)))
  let hi (j : ℕ) := max (F (poleHeight n j)) (F (poleHeight n (j + 1)))
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh (j : Fin (n - 1)) : (N : ℝ) / 64 < hi j - lo j := by
    have hj : (j : ℕ) + 1 < n := by omega
    have hdiff := B.angular_excursion hn hj
    let a := (B.point (poleHeight n j)).arg
    let b := (B.point (poleHeight n (j + 1))).arg
    have he : hi j - lo j = (N : ℝ) * |b - a| := by
      dsimp [hi, lo]
      rw [max_sub_min_eq_abs, show F (poleHeight n (j + 1)) - F (poleHeight n j) = (N : ℝ) * (b - a) by
        dsimp [F, HeightBranch.phase, a, b]; ring, abs_mul, abs_of_pos hN']
    rw [he]
    rw [div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left hdiff hN'
  have hI (j : Fin (n - 1)) : Icc (poleHeight n j) (poleHeight n (j + 1)) ⊆ heightBand n := by
    intro y hy
    exact ⟨(poleHeight_mem (show (j : ℕ) < n by omega)).1.trans hy.1,
      hy.2.trans (poleHeight_mem (show (j : ℕ) + 1 < n by omega)).2⟩
  have hex (i : CrossingIndex n N) : ∃ y ∈ Ioo (poleHeight n i.1) (poleHeight n (i.1 + 1)),
      F y = phaseLevel (lo i.1) i.2 := by
    have hlevel := phaseLevel_mem (hh i.1) i.2.isLt
    have hab := ((poleHeight_strictMono n) (Nat.lt_succ_self (i.1 : ℕ))).le
    have hcont : ContinuousOn F (Icc (poleHeight n i.1) (poleHeight n (i.1 + 1))) :=
      (B.continuous_phase N μ).mono (hI i.1)
    rcases le_total (F (poleHeight n i.1)) (F (poleHeight n (i.1 + 1))) with h | h
    · exact intermediate_value_Ioo hab hcont (by simpa only [lo, hi, min_eq_left h, max_eq_right h] using hlevel)
    · exact intermediate_value_Ioo' hab hcont (by simpa only [lo, hi, min_eq_right h, max_eq_left h] using hlevel)
  choose y hy he using hex
  have hyBand (i : CrossingIndex n N) : y i ∈ heightBand n := hI i.1 (Ioo_subset_Icc_self (hy i))
  have injY : Function.Injective y := by
    intro i j hij
    have hj₁ : i.1 = j.1 := by
      have hsep {k l : CrossingIndex n N} (hlt : k.1 < l.1) : y k < y l := by
        have hi' : (k.1 : ℕ) + 1 ≤ l.1 := by omega
        exact (hy k).2.trans_le (((poleHeight_strictMono n).monotone hi').trans (hy l).1.le)
      rcases lt_trichotomy i.1 j.1 with h | h | h
      · exact ((hsep h).ne hij).elim
      · exact h
      · exact ((hsep h).ne hij.symm).elim
    have h₁ : phaseLevel (lo i.1) i.2 = phaseLevel (lo j.1) j.2 :=
      (he i).symm.trans ((congrArg F hij).trans (he j))
    rw [hj₁] at h₁
    exact Prod.ext hj₁ (Fin.ext ((phaseLevel_strictMono _).injective h₁))
  have injP : Function.Injective (B.parameter ∘ y) := by
    intro i j hij
    have hp : B.parameter (y i) = B.parameter (y j) := hij
    exact injY (B.parameter_injOn hn (hyBand i) (hyBand j) hp)
  refine ⟨y, injP, ?_⟩
  intro i
  refine ⟨hy i, ?_⟩
  have hc : Real.cos (F (y i)) = 0 := (congrArg Real.cos (he i)).trans (cos_phaseLevel _ _)
  calc
    _ = ‖μ‖ * ‖B.point (y i)‖^N * Real.cos (F (y i)) := readout_eq_cos μ (B.point (y i)) N
    _ = 0 := by rw [hc, mul_zero]

end SingleResidueQuartic.Lower
