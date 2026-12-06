module

public import SingleResidueQuartic.LowerStrip
public import SingleResidueQuartic.LowerGapRoots
public import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The oscillating marked root of the frozen affine pencil

The branch is read first at height `y`. Only then is the genuine affine
pencil parameter recovered as `-1/g(w)`. Root counting, not an assumed
continuation of a chosen polynomial root, gives injectivity and separation.
-/

@[expose] public noncomputable section

open scoped Topology Polynomial
open Set Filter Polynomial

namespace SingleResidueQuartic.Lower

/-- The full compact height interval of §4. -/
def heightBand (n : ℕ) : Set ℝ := Icc (poleHeight n 0) 1

/-- The height description, before changing to the affine pencil parameter. -/
structure HeightBranch (n : ℕ) where
  offset : ℝ → ℝ
  continuous_offset : ContinuousOn offset (heightBand n)
  strip_root : ∀ y ∈ heightBand n, offset y ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8) ∧
    stripEquation n (offset y) y = 0

/-- Build the actual graph. The analytic implicit root at each height must
agree locally with the unique strip root, including one-sided agreement at the endpoints. -/
theorem exists_heightBranch {n : ℕ} (hn : 2 ≤ n) : Nonempty (HeightBranch n) := by
  classical
  let U (y : ℝ) : ℝ := if h : y ∈ heightBand n then (existsUnique_strip_zero hn h).exists.choose else 0
  have hU (y : ℝ) (hy : y ∈ heightBand n) : U y ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8) ∧
      stripEquation n (U y) y = 0 := by
    simpa only [U, dite_eq_left hy] using (existsUnique_strip_zero hn hy).exists.choose_spec
  refine ⟨⟨U, ?_, hU⟩⟩
  intro y hy
  have hy' := (poleHeight_pos n 0).trans_le hy.1
  obtain ⟨hstrip, hzero⟩ := hU y hy
  have hclosed : U y ∈ strip := Ioo_subset_Icc_self hstrip
  have han := stripEquation_analyticAt (n := n) hy' hclosed
  obtain ⟨v, hv, hval, heq, _⟩ := han.exists_analyticAt_eventually_eq_zero_iff hzero
    (positive_strip_derivative hn hclosed hy).ne'
  have hv' : ∀ᶠ x in 𝓝 y, v x ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8) :=
    hv.continuousAt (isOpen_Ioo.mem_nhds (hval.symm ▸ hstrip))
  have hev : v =ᶠ[𝓝[heightBand n] y] U := by
    filter_upwards [hv'.filter_mono nhdsWithin_le_nhds, heq.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with x hx hz hband
    exact (existsUnique_strip_zero hn hband).unique ⟨hx, hz⟩ (hU x hband)
  exact hv.continuousAt.continuousWithinAt.congr_of_eventuallyEq hev.symm hval.symm

/-- The original `w` coordinate of the graph. -/
def HeightBranch.point {n : ℕ} (B : HeightBranch n) (y : ℝ) : ℂ := stripPoint (B.offset y) y

@[simp] theorem HeightBranch.point_im {n : ℕ} (B : HeightBranch n) (y : ℝ) : (B.point y).im = y :=
  stripPoint_im ..

theorem HeightBranch.continuous_point {n : ℕ} (B : HeightBranch n) :
    ContinuousOn B.point (heightBand n) := by
  have ho := B.continuous_offset
  unfold HeightBranch.point stripPoint
  fun_prop

theorem HeightBranch.imaginary_level_eq_zero {n : ℕ} (B : HeightBranch n) {y : ℝ}
    (hy : y ∈ heightBand n) : (inverseFunction n (B.point y)).im = 0 := by
  have h := B.strip_root y hy
  rw [stripEquation_eq_im (Ioo_subset_Icc_self h.1) ((poleHeight_pos n 0).trans_le hy.1)] at h
  have hz : -(inverseFunction n (B.point y)).im / 2 = 0 := h.2
  linarith

/-- The affine parameter `t = -1/s` with `s = g(w)` real on the graph. -/
def HeightBranch.parameter {n : ℕ} (B : HeightBranch n) (y : ℝ) : ℝ :=
  -((inverseFunction n (B.point y)).re)⁻¹

theorem HeightBranch.pencil_root {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) {y : ℝ}
    (hy : y ∈ heightBand n) :
    (inverseFunction n (B.point y)).re ≠ 0 ∧
      (pencil n (B.parameter y : ℂ)).eval (B.point y) = 0 ∧
      (pencil n (B.parameter y : ℂ)).derivative.eval (B.point y) ≠ 0 ∧
      ∀ w : ℂ, 0 < w.im → (pencil n (B.parameter y : ℂ)).eval w = 0 → w = B.point y :=
  inverse_level_pencil hn (by simpa using (poleHeight_pos n 0).trans_le hy.1) (B.imaginary_level_eq_zero hy)

/-- Holomorphicity away from the real poles of the original rational function. -/
theorem inverseFunction_analyticAt {n : ℕ} {w : ℂ} (hw : w.im ≠ 0) :
    AnalyticAt ℂ (inverseFunction n) w := by
  unfold inverseFunction
  apply Finset.analyticAt_fun_sum
  intro j _
  have hm : w - (radius n j : ℂ) ≠ 0 := fun h => hw (by simpa using congrArg Complex.im h)
  have hp : w + (radius n j : ℂ) ≠ 0 := fun h => hw (by simpa using congrArg Complex.im h)
  exact (analyticAt_const.div (analyticAt_id.sub analyticAt_const) hm).sub
    (analyticAt_const.div (analyticAt_id.add analyticAt_const) hp)

theorem HeightBranch.continuous_parameter {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) :
    ContinuousOn B.parameter (heightBand n) := by
  intro y hy
  have him : (B.point y).im ≠ 0 := by simpa using ((poleHeight_pos n 0).trans_le hy.1).ne'
  have h := (inverseFunction_analyticAt (n := n) him).continuousAt.comp_continuousWithinAt (B.continuous_point y hy)
  exact (Complex.continuous_re.continuousAt.comp_continuousWithinAt h).inv₀
    (B.pencil_root hn hy).1 |>.neg

theorem HeightBranch.parameter_injOn {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) :
    InjOn B.parameter (heightBand n) := by
  intro x hx y hy he
  have hroot := (B.pencil_root hn hy).2.1
  rw [← he] at hroot
  have h := (B.pencil_root hn hx).2.2.2 (B.point y)
    (by simpa using (poleHeight_pos n 0).trans_le hy.1) hroot
  simpa using congrArg Complex.im h.symm

/-- `arg` expressed in the height graph coordinate. -/
theorem HeightBranch.point_arg {n : ℕ} (B : HeightBranch n) {y : ℝ} (hy : 0 < y) :
    (B.point y).arg = Real.pi / 2 - Real.arctan (B.offset y) := by
  have him : 0 < (B.point y).im := by simpa
  rw [Complex.arg_eq_pi_div_two_sub_arctan_of_im_pos him, HeightBranch.point,
    stripPoint_re, stripPoint_im, mul_div_cancel_left₀ _ hy.ne']

/-- A rational lower estimate enough for the paper's strict `1/64` excursion. -/
theorem arctan_sample_bound : (1 / 128 : ℝ) < Real.arctan (1 / 96) := by
  have h := (abs_le.mp (Real.abs_arctan_sub_self_le (1 / 96))).1
  norm_num at h ⊢
  linarith

/-- Every adjacent pair of actual marked sample points has an angular excursion
larger than `1/64`. This concerns the exact rational pencil, at its real parameters. -/
theorem HeightBranch.angular_excursion {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) {j : ℕ}
    (hj : j + 1 < n) :
    1 / 64 < |(B.point (poleHeight n (j + 1))).arg - (B.point (poleHeight n j)).arg| := by
  let x := poleHeight n j
  let y := poleHeight n (j + 1)
  have hs₁ := B.strip_root x (poleHeight_mem (show j < n by omega))
  have hs₂ := B.strip_root y (poleHeight_mem hj)
  have h₁ := sample_offset hn (show j < n by omega) (Ioo_subset_Icc_self hs₁.1) hs₁.2
  have h₂ := sample_offset hn hj (Ioo_subset_Icc_self hs₂.1) hs₂.2
  change 1 / 96 < -(alternator j) * B.offset x at h₁
  change 1 / 96 < -(alternator (j + 1)) * B.offset y at h₂
  rw [alternator_succ, neg_neg] at h₂
  change 1 / 64 < |(B.point y).arg - (B.point x).arg|
  rw [B.point_arg (poleHeight_pos _ _), B.point_arg (poleHeight_pos _ _)]
  have ht (u : ℝ) (h : 1 / 96 < u) : 1 / 128 < Real.arctan u :=
    arctan_sample_bound.trans (Real.arctan_strictMono h)
  have hl (u : ℝ) (h : 1 / 96 < -u) : Real.arctan u < -(1 / 128 : ℝ) := by
    have h' := ht (-u) h
    rw [Real.arctan_neg] at h'
    linarith
  have hAlt : alternator j = 1 ∨ alternator j = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    simpa using alternator_sq j
  rcases hAlt with hsgn | hsgn
  · rw [hsgn, neg_one_mul] at h₁
    rw [hsgn, one_mul] at h₂
    exact lt_abs.mpr (Or.inr (by linarith [hl _ h₁, ht _ h₂]))
  · rw [hsgn, neg_neg, one_mul] at h₁
    rw [hsgn, neg_one_mul] at h₂
    exact lt_abs.mpr (Or.inl (by linarith [ht _ h₁, hl _ h₂]))

/-- The point lies strictly inside the radius-two circle centered at `2i`. -/
theorem HeightBranch.inside_radius_two {n : ℕ} (B : HeightBranch n) {y : ℝ}
    (hy : y ∈ heightBand n) : ‖B.point y - 2 * Complex.I‖ < 2 := by
  have hU := (B.strip_root y hy).1
  have hy' := (poleHeight_pos n 0).trans_le hy.1
  have hu : |B.offset y| ≤ 1 / 8 := abs_le.mpr ⟨hU.1.le, hU.2.le⟩
  have hprod : |y * B.offset y| ≤ y * (1 / 8) := by
    rw [abs_mul, abs_of_pos hy']
    exact mul_le_mul_of_nonneg_left hu hy'.le
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hprod 2
  rw [sq_abs] at hsq
  have hab : y^2 ≤ y := by nlinarith [mul_nonneg hy'.le (sub_nonneg.mpr hy.2)]
  have hsq' : ‖B.point y - 2 * Complex.I‖ ^ 2 < (2 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [HeightBranch.point, Complex.sub_re, Complex.sub_im, stripPoint_re, stripPoint_im,
      Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, sub_zero]
    nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by decide : (2:ℕ) ≠ 0)).mp hsq'

/-- One rational enclosing circle works on the entire height interval. Its
radius is strictly below two, so every point of the closed disk is nonreal. -/
theorem HeightBranch.exists_enclosing_radius {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) :
    ∃ R : ℚ, 0 < (R : ℝ) ∧ (R : ℝ) < 2 ∧
      ∀ y ∈ heightBand n, ‖B.point y - 2 * Complex.I‖ < (R : ℝ) := by
  have hne : (heightBand n).Nonempty := ⟨poleHeight n 0, poleHeight_mem (by omega)⟩
  have hcont : ContinuousOn (fun y => ‖B.point y - 2 * Complex.I‖) (heightBand n) :=
    (B.continuous_point.sub continuousOn_const).norm
  obtain ⟨y, hy, hm⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  obtain ⟨R, hr, hR⟩ := exists_rat_btwn (B.inside_radius_two hy)
  exact ⟨R, (norm_nonneg _).trans_lt hr, hR, fun x hx => (hm hx).trans_lt hr⟩

/-- Every point of the closed circle in `Z`-coordinates maps into the upper half-plane. -/
theorem circleCoordinate_im_pos {R : ℚ} (hp : 0 < (R : ℝ)) (hr : (R : ℝ) < 2) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : 0 < ((circleCoordinate R).eval z).im := by
  have hi := (abs_le.mp ((Complex.abs_im_le_norm z).trans hz)).1
  have hmul := mul_le_mul_of_nonneg_left hi hp.le
  simp only [circleCoordinate, eval_add, eval_mul, eval_C, eval_X, Complex.add_im, Complex.mul_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    add_zero, Complex.ratCast_re, Complex.ratCast_im]
  linarith

/-- Separation and residue for the actual unit-disk inputs `A,B` of §3 at the
parameters in the branch. The center is not a root and the boundary has no zero. -/
theorem HeightBranch.circle_root {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) {y : ℝ}
    (hy : y ∈ heightBand n) {R : ℚ} (hp : 0 < (R : ℝ)) (hr : (R : ℝ) < 2)
    (hyR : ‖B.point y - 2 * Complex.I‖ < (R : ℝ)) (N : ℕ) :
    let z := (B.point y - 2 * Complex.I) / (R : ℂ)
    let Den := circleDenominator n R (B.parameter y : ℂ)
    let Num := circleNumerator n N R (B.parameter y : ℂ)
    ‖z‖ < 1 ∧ z ≠ 0 ∧ Den.eval z = 0 ∧ Den.derivative.eval z ≠ 0 ∧ Num.eval z ≠ 0 ∧
      (∀ w : ℂ, ‖w‖ ≤ 1 → Den.eval w = 0 → w = z) ∧ Den.eval 0 ≠ 0 ∧
        TauCeti.Contour.residue (fun v => Num.eval v / Den.eval v) z = B.point y ^ N := by
  dsimp only
  let z := (B.point y - 2 * Complex.I) / (R : ℂ)
  let W := circleCoordinate R
  let Den := circleDenominator n R (B.parameter y : ℂ)
  let Num := circleNumerator n N R (B.parameter y : ℂ)
  have hR : (R : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_ratCast]
    exact_mod_cast hp.ne'
  have hw (w : ℂ) : W.eval w = 2 * Complex.I + (R : ℂ) * w := by simp [W, circleCoordinate]
  have hWz : W.eval z = B.point y := by
    rw [hw]
    dsimp [z]
    field_simp
    ring
  have hnorm : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_div, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
      div_lt_one hp]
    exact hyR
  have hcenter : z ≠ 0 := by
    intro h
    have hk := hWz
    rw [h, hw, mul_zero, add_zero] at hk
    have hi := congrArg Complex.im hk
    simp [Complex.mul_im] at hi
    linarith [hy.2]
  have hpoint : B.point y ≠ 0 := by
    intro h
    have hy' := (poleHeight_pos n 0).trans_le hy.1
    have hh := congrArg Complex.im h
    simp at hh
    linarith
  obtain ⟨_, hroot, hsimple, huniq⟩ := B.pencil_root hn hy
  have hz : Den.eval z = 0 := by
    rw [show Den = (pencil n (B.parameter y : ℂ)).comp W from rfl, eval_comp, hWz, hroot]
  have hs : Den.derivative.eval z ≠ 0 := by
    have hw' : W.derivative = C (R : ℂ) := by simp [W, circleCoordinate]
    rw [show Den = (pencil n (B.parameter y : ℂ)).comp W from rfl, derivative_comp, eval_mul,
      hw', eval_C, eval_comp, hWz]
    exact mul_ne_zero hR hsimple
  have ha : Num.eval z ≠ 0 := by
    rw [show Num = W ^ N * Den.derivative from circleNumerator_eq .., eval_mul, eval_pow, hWz]
    exact mul_ne_zero (pow_ne_zero _ hpoint) hs
  have hone (w : ℂ) (hwb : ‖w‖ ≤ 1) (hwr : Den.eval w = 0) : w = z := by
    rw [show Den = (pencil n (B.parameter y : ℂ)).comp W from rfl, eval_comp] at hwr
    have he := huniq (W.eval w) (circleCoordinate_im_pos hp hr hwb) hwr
    rw [← hWz, hw, hw, add_right_inj] at he
    exact mul_left_cancel₀ hR he
  refine ⟨hnorm, hcenter, hz, hs, ha, hone, fun h => hcenter (hone 0 (by simp) h).symm, ?_⟩
  rw [circle_residue hz hs, ← hw, hWz]

end SingleResidueQuartic.Lower
