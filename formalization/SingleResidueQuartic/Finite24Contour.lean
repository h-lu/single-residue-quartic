module

public import SingleResidueQuartic.Finite24Crossing
public import SingleResidueQuartic.LowerReturnResidue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The actual finite-η residue and the unperturbed angular integral

This is the exact input to the later comparison with the normalized
finite-ε displacement. The contour is the actual circle of radius
sqrt(h), not the reference unit circle. The unique zero proved here
is a zero of the first-variation integral, not a perturbed cycle.
-/

@[expose] public noncomputable section
namespace SingleResidueQuartic.Finite24

open SingleResidueQuartic.Lower
open Set Metric Filter
open scoped Topology Polynomial

def realResidue (u : ℝ) : ℝ := (Rf (u:ℂ)).re

theorem realResidue_unique_simple_zero :
    ∃ u : ℝ, |u|<(widthQ:ℝ) ∧ realResidue u=0 ∧ deriv realResidue u≠0 ∧
      ∀ v : ℝ, |v|≤(widthQ:ℝ) → realResidue v=0 → v=u := by
  let J := Icc (-(widthQ:ℝ)) (widthQ:ℝ)
  have hw : 0<(widthQ:ℝ) := by norm_num [widthQ]
  have hJ : -(widthQ:ℝ)≤(widthQ:ℝ) := by linarith
  have hcont : ContinuousOn realResidue J := by
    intro v hv
    have hd := Rf_real_hasDerivAt (marked_on_bracket (abs_le.mpr hv)).1
    exact hd.continuousAt.continuousWithinAt
  have hanti : StrictAntiOn realResidue J := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) hcont
    intro v hv
    have hh := (real_residue_derivative_bounds (abs_le.mpr (interior_subset hv))).2
    change deriv realResidue v < -1/100000 at hh
    linarith
  have hl : 0<realResidue (-(widthQ:ℝ)) := by
    have h := residue_left_sign
    change (1/2^86:ℝ)<realResidue (-(widthQ:ℝ)) at h
    linarith
  have hr : realResidue (widthQ:ℝ)<0 := by
    have h := residue_right_sign
    change realResidue (widthQ:ℝ) < -(1/2^86:ℝ) at h
    linarith
  obtain ⟨u,hu,hzero⟩ := intermediate_value_Icc' hJ hcont
    (show (0:ℝ)∈Icc (realResidue (widthQ:ℝ)) (realResidue (-(widthQ:ℝ))) from ⟨hr.le,hl.le⟩)
  have hder := (real_residue_derivative_bounds (abs_le.mpr hu)).2
  refine ⟨u,abs_lt.mpr ⟨?_,?_⟩,hzero,?_,fun v hv hv0 => ?_⟩
  · exact lt_of_le_of_ne hu.1 (fun h => by rw [h] at hl; linarith)
  · exact lt_of_le_of_ne hu.2 (fun h => by rw [h] at hzero; linarith)
  · change deriv realResidue u < -1/100000 at hder
    linarith
  · exact hanti.injOn (abs_le.mp hv) hu (hv0.trans hzero.symm)

def clearedDifferential (u z : ℂ) : ℂ :=
  (atInput Af u).eval z / (atInput Bf u).eval z

theorem physical_quotient_exact (u : ℂ) {z : ℂ} (hz : z≠0) :
    clearedDifferential u z =
      evalPlane T (point (energy u) z)/evalPlane S (point (energy u) z) := by
  rw [clearedDifferential,eval_atInput,eval_atInput,Af_exact u hz,Bf_exact u hz]
  exact mul_div_mul_left _ _ (pow_ne_zero 6 hz)

theorem clearedDifferential_residue {u : ℝ} (hu : |u|≤(widthQ:ℝ)) :
    TauCeti.Contour.residue (clearedDifferential (u:ℂ)) (markRoot (u:ℂ)) = Rf (u:ℂ) := by
  have hm := (marked_on_bracket hu).1
  have ha : AnalyticAt ℂ (fun z => (atInput Af (u:ℂ)).eval z) (markRoot (u:ℂ)) :=
    AnalyticOnNhd.eval_polynomial _ _ (mem_univ _)
  have hb : AnalyticAt ℂ (fun z => (atInput Bf (u:ℂ)).eval z) (markRoot (u:ℂ)) :=
    AnalyticOnNhd.eval_polynomial _ _ (mem_univ _)
  unfold clearedDifferential
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero ha hb hm.zero
    (by rw [((atInput Bf (u:ℂ)).hasDerivAt _).deriv]; exact hm.simple),
    ((atInput Bf (u:ℂ)).hasDerivAt _).deriv,
    derivative_atInput,eval_atInput,eval_atInput,Rf,atMark]
  rfl

theorem clearedDifferential_simple_pole {u : ℝ} (hu : |u|≤(widthQ:ℝ)) :
    meromorphicOrderAt (clearedDifferential (u:ℂ)) (markRoot (u:ℂ)) = -1 := by
  have hm := (marked_on_bracket hu).1
  have ha : AnalyticAt ℂ (fun z => (atInput Af (u:ℂ)).eval z) (markRoot (u:ℂ)) :=
    AnalyticOnNhd.eval_polynomial _ _ (mem_univ _)
  have hb : AnalyticAt ℂ (fun z => (atInput Bf (u:ℂ)).eval z) (markRoot (u:ℂ)) :=
    AnalyticOnNhd.eval_polynomial _ _ (mem_univ _)
  exact TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one ha hm.numerator_ne_zero hb hm.zero
    (by rw [((atInput Bf (u:ℂ)).hasDerivAt _).deriv]; exact hm.simple)

theorem clearedDifferential_analytic {u : ℝ} (hu : |u|≤(widthQ:ℝ)) {z : ℂ}
    (hz : ‖z‖≤radiusReal u) (hn : z≠markRoot (u:ℂ)) :
    AnalyticAt ℂ (clearedDifferential (u:ℂ)) z := by
  have ha : AnalyticAt ℂ (fun z => (atInput Af (u:ℂ)).eval z) z :=
    AnalyticOnNhd.eval_polynomial _ _ (mem_univ _)
  have hb : AnalyticAt ℂ (fun z => (atInput Bf (u:ℂ)).eval z) z :=
    AnalyticOnNhd.eval_polynomial _ _ (mem_univ _)
  exact ha.div hb (fun h0 => hn ((marked_on_bracket hu).2.2.2 z hz h0))

theorem physical_circleIntegral {u : ℝ} (hu : |u|≤(widthQ:ℝ)) :
    circleIntegral (clearedDifferential (u:ℂ)) 0 (radiusReal u) =
      2*(Real.pi:ℂ)*Complex.I*Rf (u:ℂ) := by
  have hm := marked_on_bracket hu
  have ha : AnalyticAt ℂ (fun z => (atInput Af (u:ℂ)).eval z) (markRoot (u:ℂ)) :=
    AnalyticOnNhd.eval_polynomial _ _ (mem_univ _)
  have hb : AnalyticAt ℂ (fun z => (atInput Bf (u:ℂ)).eval z) (markRoot (u:ℂ)) :=
    AnalyticOnNhd.eval_polynomial _ _ (mem_univ _)
  have hmer : MeromorphicAt (clearedDifferential (u:ℂ)) (markRoot (u:ℂ)) :=
    ha.meromorphicAt.div hb.meromorphicAt
  rw [TauCeti.Contour.circleIntegral_eq_residue
    (z₀:=markRoot (u:ℂ)) (by simpa only [mem_ball,dist_zero_right] using hm.2.2.1)
      hmer ?_,
    clearedDifferential_residue hu]
  intro z hz hn
  exact clearedDifferential_analytic hu (by simpa only [mem_closedBall,dist_zero_right] using hz) hn

theorem energy_real (u : ℝ) : energy (u:ℂ)=(hReal u:ℂ) := by
  simp [energy,hReal,Complex.ofReal_ratCast]

private theorem real_radius_sq {u : ℝ} (hu : |u|≤(widthQ:ℝ)) :
    (radiusReal u:ℂ)^2 = energy (u:ℂ) := by
  have h := (radiusReal_bounds hu).1
  have hpos : 0<hReal u := Real.sqrt_pos.mp (by change 0 < radiusReal u; linarith)
  rw [energy_real,← Complex.ofReal_pow,show radiusReal u^2=hReal u from Real.sq_sqrt hpos.le]

private theorem point_eq_normalized {r z : ℂ} (hr : r≠0) (hz : z≠0) :
    point (r^2) (r*z)=fiberPoint 2 r z := by
  have hx : unscaledX (r^2) (r*z)=flatX r z := by
    unfold unscaledX flatX
    field_simp
  have hv : unscaledV (r^2) (r*z)=flatV r z := by
    unfold unscaledV flatV
    field_simp
  simp [point,fiberPoint,hx,hv]

private theorem circle_point {u : ℝ} (hu : |u|≤(widthQ:ℝ)) (θ : ℝ) :
    point (energy (u:ℂ)) (circleMap 0 (radiusReal u) θ) = realPoint (anglePoint 2 (hReal u) θ) := by
  have hr : (radiusReal u:ℂ)≠0 := by
    exact_mod_cast ((radiusReal_bounds hu).1.trans' (by norm_num : (0:ℝ)<1)).ne'
  have hc : circleMap 0 (radiusReal u) θ =
      (radiusReal u:ℂ)*circleMap 0 1 θ := by simp [circleMap_zero]
  rw [hc,← real_radius_sq hu,point_eq_normalized hr (circleMap_unit_ne_zero θ)]
  exact fiberPoint_anglePoint 2 (hReal u) θ

private theorem circle_norm {u : ℝ} (hu : |u|≤(widthQ:ℝ)) (θ : ℝ) :
    ‖circleMap 0 (radiusReal u) θ‖=radiusReal u := by
  rw [norm_circleMap_zero,abs_of_pos ((radiusReal_bounds hu).1.trans' (by norm_num : (0:ℝ)<1))]

private theorem contour_integrand {u : ℝ} (hu : |u|≤(widthQ:ℝ)) (θ : ℝ) :
    deriv (circleMap 0 (radiusReal u)) θ *
      clearedDifferential (u:ℂ) (circleMap 0 (radiusReal u) θ) =
      Complex.I*(evalPhysical T (anglePoint 2 (hReal u) θ)*
        realCoordinate 2 (anglePoint 2 (hReal u) θ)/
        evalPhysical S (anglePoint 2 (hReal u) θ)) := by
  have hz : circleMap 0 (radiusReal u) θ ≠ 0 := by
    intro hz
    have h := circle_norm hu θ
    rw [hz,norm_zero] at h
    linarith [(radiusReal_bounds hu).1]
  have hcoord : realCoordinate 2 (anglePoint 2 (hReal u) θ)=circleMap 0 (radiusReal u) θ := by
    rw [anglePoint_coordinate_unit]
    simp [circleMap_zero,radiusReal]
  rw [deriv_circleMap,physical_quotient_exact _ hz,circle_point hu θ,hcoord]
  simp only [evalPhysical]
  ring

/-- The exact first-variation angular integral with the actual finite η.
This does not assume a quantitative analytic flow for nonzero ε. -/
theorem angularVariation_fixed_eta {u : ℝ} (hu : |u|≤(widthQ:ℝ)) :
    angularVariation 2 1 T S (hReal u) = 2*Real.pi*realResidue u := by
  let F := fun θ => deriv (circleMap 0 (radiusReal u)) θ *
    clearedDifferential (u:ℂ) (circleMap 0 (radiusReal u) θ)
  have hF : Continuous F := by
    have hc : Continuous (circleMap 0 (radiusReal u)) := continuous_circleMap _ _
    have hd : Continuous (fun θ => deriv (circleMap 0 (radiusReal u)) θ) := by
      simp only [deriv_circleMap]
      exact hc.mul continuous_const
    have hg : Continuous (fun θ => clearedDifferential (u:ℂ) (circleMap 0 (radiusReal u) θ)) := by
      apply continuous_iff_continuousAt.mpr
      intro θ
      exact (clearedDifferential_analytic hu (circle_norm hu θ).le
        (fun h => (marked_on_bracket hu).2.2.1.ne (h ▸ circle_norm hu θ))).continuousAt.comp
          hc.continuousAt
    exact hd.mul hg
  have hi := Complex.imCLM.intervalIntegral_comp_comm (a:=0) (b:=2*Real.pi)
    (hF.intervalIntegrable (μ:=MeasureTheory.volume) _ _)
  change (∫ θ in 0..2*Real.pi,(F θ).im) = (∫ θ in 0..2*Real.pi,F θ).im at hi
  have hcont : angularVariation 2 1 T S (hReal u) =
      (circleIntegral (clearedDifferential (u:ℂ)) 0 (radiusReal u)).im := by
    change angularVariation 2 1 T S (hReal u) = (∫ θ in 0..2*Real.pi,F θ).im
    rw [← hi,angularVariation]
    apply intervalIntegral.integral_congr
    intro θ _
    change ((1:ℂ)*evalPhysical T (anglePoint 2 (hReal u) θ)*
      realCoordinate 2 (anglePoint 2 (hReal u) θ)/evalPhysical S (anglePoint 2 (hReal u) θ)).re = (F θ).im
    rw [show F θ=_ from contour_integrand hu θ]
    simp [Complex.mul_im]
  rw [hcont,physical_circleIntegral hu,realResidue]
  simp [Complex.mul_re,Complex.mul_im]

end SingleResidueQuartic.Finite24
