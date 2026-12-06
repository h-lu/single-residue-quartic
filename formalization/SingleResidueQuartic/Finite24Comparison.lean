module

public import SingleResidueQuartic.Finite24Flow
public import SingleResidueQuartic.Finite24Contour
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Fixed-parameter quantitative comparison

The displacement is the actual path integral of Finite24Flow. We use
Cauchy's first derivative estimate on a slightly smaller lambda disk,
followed by the mean-value inequality. This attains the same strict
constants as the coefficient-series estimate of §6 without requiring
regularity on the boundary of the open parameter polydisk.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Finite24

open Set Metric Filter ContinuousMap SingleResidueQuartic.Lower
open scoped Topology Interval

theorem width_lt_initialRadius : (widthQ : ℝ) < initialRadius := by
  norm_num [widthQ,initialRadius]

private theorem width_lt_tube : (widthQ : ℝ) < (tubeQ : ℝ) := by
  norm_num [widthQ,tubeQ]

theorem lambdaStar_pos : 0 < lambdaStar := by
  unfold lambdaStar
  positivity

private theorem lambdaStar_lt_radius' : lambdaStar < 3/4*lambdaRadius := by
  have h : (1/2^550 : ℚ) < 3/4*(1/2^180) := by decide +kernel
  unfold lambdaStar lambdaRadius
  simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using
    (Rat.cast_lt (K := ℝ)).mpr h

theorem lambdaStar_lt_radius : lambdaStar < lambdaRadius := by
  have h : (3/4 : ℝ)*lambdaRadius < lambdaRadius := by
    unfold lambdaRadius
    norm_num
  exact lambdaStar_lt_radius'.trans h

theorem real_fixed_parameters {u : ℝ} (hu : |u| < initialRadius) :
    ((lambdaStar : ℂ),(u : ℂ)) ∈ flowDomain := by
  apply (flowDomain_iff _).mpr
  refine ⟨?_,by simpa using hu⟩
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos lambdaStar_pos] using lambdaStar_lt_radius

theorem angularFlow_zero {u : ℂ} (hu : ‖u‖ < initialRadius) :
    angularFlow (0,u) = ContinuousMap.const _ u := by
  have hp : ((0:ℂ),u) ∈ flowDomain := (flowDomain_iff _).mpr ⟨by norm_num [lambdaRadius],hu⟩
  have h := angularFlow_fixed hp
  have he : complexPicardStep tubeField turnAngle angleScale
      ((0,u),angularFlow (0,u)) = ContinuousMap.const _ u := by
    ext t
    simp [complexPicardStep, smul_eq_mul]
  exact h.symm.trans he

private theorem phi_zero_re (θ : ℝ) {u : ℝ} (hu : |u| ≤ (tubeQ : ℝ)) :
    (angularPhi 0 θ u).re =
      (evalPhysical T (anglePoint 2 (hReal u) θ) * realCoordinate 2 (anglePoint 2 (hReal u) θ) /
        evalPhysical S (anglePoint 2 (hReal u) θ)).re := by
  rw [← Complex.ofReal_zero, angularPhi_real 0 θ hu, Complex.ofReal_re,
    mul_zero, angularK_zero]
  let q := anglePoint 2 (hReal u) θ
  have hS : evalPhysical S q ≠ 0 := by
    intro h
    have hs := (angular_value_bounds θ (u := (u : ℂ)) (by simpa using hu)).1
    rw [angularValue,angularPoint_real θ hu,show evalPlane S (realPoint q) = evalPhysical S q from rfl,
      h,norm_zero] at hs
    norm_num at hs
  have hSc : (starRingEnd ℂ) (evalPhysical S q) ≠ 0 := by simpa using hS
  have he : (weightedProduct 1 T S q * realCoordinate 2 q)/(speedFactor S q : ℂ) =
      evalPhysical T q * realCoordinate 2 q / evalPhysical S q := by
    rw [speedFactor, ← Complex.mul_conj, weightedProduct, one_mul]
    field_simp
    change evalPhysical T q * (starRingEnd ℂ) (evalPhysical S q) * realCoordinate 2 q =
      evalPhysical T q * realCoordinate 2 q * (starRingEnd ℂ) (evalPhysical S q)
    ring
  have hh := congrArg Complex.re he
  rw [Complex.div_ofReal_re] at hh
  change energyRate 2 24 1 T S 0 q / (2*speedFactor S q) = _
  rw [energyRate, zero_mul,zero_mul,add_zero,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hh

/-- Real restriction of the normalized displacement, including lambda=0. -/
def realDisplacement (l u : ℝ) : ℝ :=
  (normalizedDisplacement ((l : ℂ),(u : ℂ))).re

theorem normalizedDisplacement_zero_eq_residue {u : ℝ} (hu : |u| ≤ (widthQ : ℝ)) :
    realDisplacement 0 u = realResidue u := by
  have hU : ‖(u : ℂ)‖ < initialRadius := by
    simpa using hu.trans_lt width_lt_initialRadius
  have hp : ((0 : ℂ),(u : ℂ)) ∈ flowDomain :=
    (flowDomain_iff _).mpr ⟨by norm_num [lambdaRadius],hU⟩
  let f := flowQuotient ((0:ℂ),(u:ℂ))
  have hi := Complex.reCLM.intervalIntegral_comp_comm (a := 0) (b := 1)
    (f.continuous_extend.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  change (∫ s in 0..1, (f.extend s).re) = (∫ s in 0..1, f.extend s).re at hi
  change (complexUnitIntegral f ⟨1,by simp⟩).re = realResidue u
  rw [complexUnitIntegral_apply, ← hi]
  let g := fun θ : ℝ => (evalPhysical T (anglePoint 2 (hReal u) θ) *
    realCoordinate 2 (anglePoint 2 (hReal u) θ)/evalPhysical S (anglePoint 2 (hReal u) θ)).re
  have he : (∫ s in 0..1, (f.extend s).re) = ∫ s in 0..1, g ((2*Real.pi)*s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hs
    change (f.extend s).re = g ((2*Real.pi)*s)
    rw [f.extend_of_mem hs', show f = flowQuotient (0,(u:ℂ)) from rfl, flowQuotient_apply hp,
      angularFlow_zero hU, ContinuousMap.const_apply]
    exact phi_zero_re _ (hu.trans width_lt_tube.le)
  rw [he, intervalIntegral.integral_comp_mul_left g (by positivity : (2*Real.pi:ℝ)≠0),
    mul_zero,mul_one]
  have hg : (∫ θ in 0..2*Real.pi,g θ) = angularVariation 2 1 T S (hReal u) := by
    unfold angularVariation
    simp [g]
  rw [hg,angularVariation_fixed_eta hu, smul_eq_mul]
  field_simp

def valueErrorCap : ℝ :=
  fieldBound/(3/4*lambdaRadius-lambdaStar)*lambdaStar

private theorem valueErrorCap_lt : valueErrorCap < (1/2^239 : ℝ) := by
  have h : (2^130 : ℚ)/(3/4*(1/2^180)-1/2^550)*(1/2^550) < 1/2^239 := by decide +kernel
  unfold valueErrorCap fieldBound lambdaRadius lambdaStar
  simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,Rat.cast_sub] using
    (Rat.cast_lt (K := ℝ)).mpr h

private theorem valueErrorCap_nonneg : 0 ≤ valueErrorCap := by
  unfold valueErrorCap
  exact mul_nonneg (div_nonneg fieldBound_nonneg (sub_nonneg.mpr lambdaStar_lt_radius'.le)) lambdaStar_pos.le

/-- The uniform complex value error, for every input in the full open
launch disk. The field is evaluated at the exact positive lambdaStar. -/
theorem fixed_displacement_value_error_cap {u : ℂ} (hu : ‖u‖ < initialRadius) :
    ‖normalizedDisplacement ((lambdaStar : ℂ),u)-normalizedDisplacement (0,u)‖ ≤ valueErrorCap := by
  let f := fun l : ℂ => normalizedDisplacement (l,u)
  have hdom (l : ℂ) (hl : ‖l‖ ≤ 3/4*lambdaRadius) : (l,u) ∈ flowDomain :=
    (flowDomain_iff _).mpr ⟨hl.trans_lt (by norm_num [lambdaRadius]),hu⟩
  have ha (l : ℂ) (hl : ‖l‖ ≤ 3/4*lambdaRadius) : AnalyticAt ℂ f l :=
    (normalizedDisplacement_analytic _ (hdom l hl)).fun_comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl
  have hb (l : ℂ) (hl : ‖l‖ ≤ 3/4*lambdaRadius) : ‖f l‖ ≤ fieldBound :=
    normalizedDisplacement_bound (hdom l hl)
  have hl : ‖(lambdaStar : ℂ)‖ = lambdaStar := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos lambdaStar_pos]
  have h := norm_sub_le_of_analytic_disk lambdaStar_pos.le lambdaStar_lt_radius' ha hb
    (z := (lambdaStar : ℂ)) (w := 0) hl.le (by simpa using lambdaStar_pos.le)
  simpa [f,hl,valueErrorCap,abs_of_pos lambdaStar_pos] using h

theorem fixed_displacement_value_error {u : ℂ} (hu : ‖u‖ < initialRadius) :
    ‖normalizedDisplacement ((lambdaStar : ℂ),u)-normalizedDisplacement (0,u)‖ < (1/2^239 : ℝ) :=
  (fixed_displacement_value_error_cap hu).trans_lt valueErrorCap_lt

def displacementError (u : ℂ) : ℂ :=
  normalizedDisplacement ((lambdaStar : ℂ),u)-normalizedDisplacement (0,u)

theorem displacementError_analytic {u : ℂ} (hu : ‖u‖ < initialRadius) :
    AnalyticAt ℂ displacementError u := by
  have hl : ‖(lambdaStar : ℂ)‖ < lambdaRadius := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos lambdaStar_pos] using lambdaStar_lt_radius
  have hp := (flowDomain_iff ((lambdaStar : ℂ),u)).mpr ⟨hl,hu⟩
  have hp₀ := (flowDomain_iff ((0 : ℂ),u)).mpr ⟨by norm_num [lambdaRadius],hu⟩
  exact ((normalizedDisplacement_analytic _ hp).fun_comp_of_eq
    (analyticAt_const.prod analyticAt_id) rfl).sub
    ((normalizedDisplacement_analytic _ hp₀).fun_comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)

theorem fixed_displacement_derivative_error_complex {u : ℝ} (hu : |u| ≤ (widthQ : ℝ)) :
    ‖deriv displacementError (u : ℂ)‖ < (1/2^205 : ℝ) := by
  have hsub : closedBall (u:ℂ) (1/2^34) ⊆ ball 0 initialRadius := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_zero_right]
    have hu' : ‖(u:ℂ)‖ ≤ (widthQ : ℝ) := by simpa using hu
    have hh := norm_le_insert' z (u:ℂ)
    have hmargin : (widthQ : ℝ)+1/2^34 < initialRadius := by norm_num [widthQ,initialRadius]
    linarith
  have hdiff : DifferentiableOn ℂ displacementError (closedBall (u:ℂ) (1/2^34)) :=
    fun z hz => (displacementError_analytic (by
      simpa only [mem_ball,dist_zero_right] using (hsub hz))).differentiableAt.differentiableWithinAt
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ)<1/2^34) (hdiff.diffContOnCl_ball Subset.rfl)
    (fun z hz => fixed_displacement_value_error_cap (by
      simpa only [mem_ball,dist_zero_right] using (hsub (sphere_subset_closedBall hz))))
  refine hc.trans_lt ?_
  have h := div_lt_div_of_pos_right valueErrorCap_lt (by norm_num : (0:ℝ)<1/2^34)
  exact h.trans_eq (by norm_num)

theorem realDisplacement_hasDerivAt {l u : ℝ}
    (hp : ((l : ℂ),(u : ℂ)) ∈ flowDomain) :
    HasDerivAt (realDisplacement l) (deriv (fun v : ℂ => normalizedDisplacement ((l : ℂ),v)) (u:ℂ)).re u := by
  have ha : AnalyticAt ℂ (fun v : ℂ => normalizedDisplacement ((l : ℂ),v)) (u:ℂ) :=
    (normalizedDisplacement_analytic _ hp).fun_comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  exact ha.differentiableAt.hasDerivAt.real_of_complex

theorem zero_displacement_deriv_eq_residue {u : ℝ} (hu : |u| ≤ (widthQ : ℝ)) :
    deriv (realDisplacement 0) u = deriv realResidue u := by
  have hp : ((0:ℂ),(u:ℂ)) ∈ flowDomain :=
    (flowDomain_iff _).mpr ⟨by norm_num [lambdaRadius], by simpa using hu.trans_lt width_lt_initialRadius⟩
  have hD := realDisplacement_hasDerivAt (l := 0) hp
  have hR : HasDerivAt realResidue (RfRate (u:ℂ)).re u := Rf_real_hasDerivAt (marked_on_bracket hu).1
  let J := Icc (-(widthQ : ℝ)) (widthQ : ℝ)
  have huJ : u ∈ J := abs_le.mp hu
  have hdiff : UniqueDiffWithinAt ℝ J u :=
    uniqueDiffOn_Icc (by norm_num [widthQ]) u huJ
  have hD' := hD.hasDerivWithinAt (s := J)
  have hR' := (hR.hasDerivWithinAt (s := J)).congr
    (fun x hx => normalizedDisplacement_zero_eq_residue (abs_le.mpr hx)) (normalizedDisplacement_zero_eq_residue hu)
  rw [hD.deriv,hR.deriv]
  exact (hD'.derivWithin hdiff).symm.trans (hR'.derivWithin hdiff)

theorem fixed_displacement_value_error_real {u : ℝ} (hu : |u| ≤ (widthQ : ℝ)) :
    |realDisplacement lambdaStar u-realResidue u| < (1/2^239 : ℝ) := by
  rw [← normalizedDisplacement_zero_eq_residue hu, realDisplacement, realDisplacement,
    ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans_lt (fixed_displacement_value_error
    (by simpa using hu.trans_lt width_lt_initialRadius))

theorem fixed_displacement_derivative_error_real {u : ℝ} (hu : |u| ≤ (widthQ : ℝ)) :
    |deriv (realDisplacement lambdaStar) u-deriv realResidue u| < (1/2^205 : ℝ) := by
  have hp := real_fixed_parameters (hu.trans_lt width_lt_initialRadius)
  have hp₀ : ((0:ℂ),(u:ℂ)) ∈ flowDomain :=
    (flowDomain_iff _).mpr ⟨by norm_num [lambdaRadius], by simpa using hu.trans_lt width_lt_initialRadius⟩
  have hd := (displacementError_analytic (u := (u:ℂ))
    (by simpa using hu.trans_lt width_lt_initialRadius)).differentiableAt.hasDerivAt.real_of_complex
  have heq : deriv (fun x : ℝ => (displacementError (x:ℂ)).re) u =
      deriv (realDisplacement lambdaStar) u-deriv (realDisplacement 0) u :=
    ((realDisplacement_hasDerivAt hp).sub (realDisplacement_hasDerivAt (l := 0) hp₀)).deriv.trans
    (by rw [(realDisplacement_hasDerivAt hp).deriv,(realDisplacement_hasDerivAt (l := 0) hp₀).deriv])
  rw [← zero_displacement_deriv_eq_residue hu, ← heq, hd.deriv]
  exact (Complex.abs_re_le_norm _).trans_lt (fixed_displacement_derivative_error_complex hu)

theorem normalizedDisplacement_zero_complex {u : ℝ} (hu : |u| ≤ (widthQ : ℝ)) :
    normalizedDisplacement (0,(u:ℂ)) = (realResidue u : ℂ) := by
  have hp : ((0:ℂ),(u:ℂ)) ∈ flowDomain :=
    (flowDomain_iff _).mpr ⟨by norm_num [lambdaRadius], by simpa using hu.trans_lt width_lt_initialRadius⟩
  apply Complex.ext
  · exact normalizedDisplacement_zero_eq_residue hu
  · simpa using normalizedDisplacement_real (l := 0) hp

/-- Strict signs and derivative at the *specified* perturbation. -/
theorem fixed_displacement_signs :
    0 < realDisplacement lambdaStar (-(widthQ : ℝ)) ∧
      realDisplacement lambdaStar (widthQ : ℝ) < 0 := by
  have hw : 0 ≤ (widthQ : ℝ) := by norm_num [widthQ]
  have hl := (abs_lt.mp (fixed_displacement_value_error_real
    (u := -(widthQ : ℝ)) (by simp [abs_of_nonneg hw]))).1
  have hr := (abs_lt.mp (fixed_displacement_value_error_real
    (u := (widthQ : ℝ)) (by simp [abs_of_nonneg hw]))).2
  have h₁ : (1/2^86 : ℝ) < realResidue (-(widthQ : ℝ)) := residue_left_sign
  have h₂ : realResidue (widthQ : ℝ) < -(1/2^86) := residue_right_sign
  have hsmall : (1/2^239 : ℝ) < 1/2^86 := by norm_num
  constructor <;> linarith

theorem fixed_displacement_slope {u : ℝ} (hu : |u| ≤ (widthQ : ℝ)) :
    -1 < deriv (realDisplacement lambdaStar) u ∧
      deriv (realDisplacement lambdaStar) u < 0 := by
  have h := abs_lt.mp (fixed_displacement_derivative_error_real hu)
  have hr : -1/40000 < deriv realResidue u ∧ deriv realResidue u < -1/100000 :=
    real_residue_derivative_bounds hu
  have hsmall : (1/2^205 : ℝ) < 1/100000 := by norm_num
  constructor <;> linarith [h.1,h.2,hr.1,hr.2]

/-- The endpoint in the angular-energy input coordinate u. -/
def angularInputReturn (l u : ℝ) : ℝ :=
  (angularSolution ((l:ℂ),(u:ℂ)) (2*Real.pi)).re

theorem angularInputReturn_eq {l u : ℝ} (hp : ((l:ℂ),(u:ℂ)) ∈ flowDomain) :
    angularInputReturn l u = u+(2*Real.pi*l)*realDisplacement l u := by
  unfold angularInputReturn realDisplacement
  rw [angularSolution_endpoint hp]
  simp [angleScale,Complex.add_re,Complex.mul_re,Complex.mul_im]

theorem angularInputReturn_hasDerivAt {l u : ℝ}
    (hl : |l| < lambdaRadius) (hu : |u| < initialRadius) :
    HasDerivAt (angularInputReturn l) (1+2*Real.pi*l*deriv (realDisplacement l) u) u := by
  have hp : ((l:ℂ),(u:ℂ)) ∈ flowDomain :=
    (flowDomain_iff _).mpr ⟨by simpa using hl,by simpa using hu⟩
  have hd := realDisplacement_hasDerivAt hp
  have hD := hd.congr_deriv hd.deriv.symm
  have he : HasDerivAt (fun v : ℝ => v+(2*Real.pi*l)*realDisplacement l v)
      (1+2*Real.pi*l*deriv (realDisplacement l) u) u :=
    (hasDerivAt_id u).add (hD.const_mul _)
  apply he.congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hu)] with v hv
  exact angularInputReturn_eq ((flowDomain_iff _).mpr ⟨by simpa using hl,by simpa using hv⟩)

theorem angularInputReturn_multiplier {u : ℝ} (hu : |u| ≤ (widthQ : ℝ)) :
    0 < deriv (angularInputReturn lambdaStar) u ∧
      deriv (angularInputReturn lambdaStar) u < 1 := by
  have hl : |lambdaStar| < lambdaRadius := by
    rw [abs_of_pos lambdaStar_pos]
    exact lambdaStar_lt_radius
  rw [(angularInputReturn_hasDerivAt hl (hu.trans_lt width_lt_initialRadius)).deriv]
  have hscale : 0 < 2*Real.pi*lambdaStar := mul_pos (mul_pos (by norm_num) Real.pi_pos) lambdaStar_pos
  have hsmall : 2*Real.pi*lambdaStar < 1 := by
    calc
      _ ≤ 8*lambdaStar := mul_le_mul_of_nonneg_right
        (by linarith [Real.pi_lt_four]) lambdaStar_pos.le
      _ < 8*lambdaRadius := mul_lt_mul_of_pos_left lambdaStar_lt_radius (by norm_num)
      _ < _ := by norm_num [lambdaRadius]
  obtain ⟨hdlo,hdhi⟩ := fixed_displacement_slope hu
  constructor
  · have hlo := mul_lt_mul_of_pos_left hdlo hscale
    linarith
  · linarith [mul_neg_of_pos_of_neg hscale hdhi]

/-- The unique bracket fixed point of the actual angular-energy endpoint,
with positive strict contraction multiplier. No orbital isolation or
physical-time return is used as a premise here. -/
theorem fixed_angularInputReturn_unique :
    ∃ u : ℝ, |u| < (widthQ : ℝ) ∧ angularInputReturn lambdaStar u = u ∧
      0 < deriv (angularInputReturn lambdaStar) u ∧
      deriv (angularInputReturn lambdaStar) u < 1 ∧
      ∀ v : ℝ, |v| ≤ (widthQ : ℝ) → angularInputReturn lambdaStar v = v → v = u := by
  let J := Icc (-(widthQ : ℝ)) (widthQ : ℝ)
  have hw : 0 < (widthQ : ℝ) := by norm_num [widthQ]
  have hJ : -(widthQ : ℝ) ≤ (widthQ : ℝ) := by linarith
  have hcont : ContinuousOn (realDisplacement lambdaStar) J := by
    intro v hv
    exact (realDisplacement_hasDerivAt
      (real_fixed_parameters ((abs_le.mpr hv).trans_lt width_lt_initialRadius))).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (realDisplacement lambdaStar) J := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) hcont
    intro v hv
    exact (fixed_displacement_slope (abs_le.mpr (interior_subset hv))).2
  obtain ⟨hl,hr⟩ := fixed_displacement_signs
  obtain ⟨u,hu,hzero⟩ := intermediate_value_Icc' hJ hcont
    (show (0:ℝ) ∈ Icc (realDisplacement lambdaStar (widthQ : ℝ))
      (realDisplacement lambdaStar (-(widthQ : ℝ))) from ⟨hr.le,hl.le⟩)
  have huv : |u| < (widthQ : ℝ) := abs_lt.mpr ⟨
    lt_of_le_of_ne hu.1 (fun h => by rw [h] at hl; linarith),
    lt_of_le_of_ne hu.2 (fun h => by rw [h] at hzero; linarith)⟩
  have hfix {v : ℝ} (hv : |v| ≤ (widthQ : ℝ)) :
      angularInputReturn lambdaStar v = v ↔ realDisplacement lambdaStar v = 0 := by
    rw [angularInputReturn_eq (real_fixed_parameters (hv.trans_lt width_lt_initialRadius)),
      add_eq_left, mul_eq_zero]
    have hpos : 0 < 2*Real.pi*lambdaStar := mul_pos (mul_pos (by norm_num) Real.pi_pos) lambdaStar_pos
    simp [hpos.ne']
  obtain ⟨hlo,hhi⟩ := angularInputReturn_multiplier huv.le
  exact ⟨u,huv,(hfix huv.le).mpr hzero,hlo,hhi,
    fun v hv h => hanti.injOn (abs_le.mp hv) hu ((hfix hv).mp h |>.trans hzero.symm)⟩

end SingleResidueQuartic.Finite24
