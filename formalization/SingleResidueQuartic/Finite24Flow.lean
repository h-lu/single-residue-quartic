module

public import SingleResidueQuartic.Finite24Angular
public import SingleResidueQuartic.ComplexPicard
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Actual one-turn angular-energy flow at the prescribed complex scales

The entire interval is obtained by one contraction, on paths bounded by
three quarters of the certified state-tube radius. The normalized
displacement is the integrated quotient, including at lambda = 0.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Finite24

open Set Metric Filter ContinuousMap SingleResidueQuartic.Lower
open scoped Topology Interval ContDiff

def pathRadius : ℝ := (3/4)*(tubeQ : ℝ)

def angleScale : ℂ := ((2*Real.pi : ℝ) : ℂ)

def turnAngle : UnitPath ℂ :=
  ⟨fun t => ((2*Real.pi*(t : ℝ) : ℝ) : ℂ), by fun_prop⟩

def tubeField (q : ℂ × ℂ × ℂ) : ℂ := angularPhi q.2.1 q.1 q.2.2

def flowDomain : Set (ℂ × ℂ) := complexFlightDomain lambdaRadius initialRadius

theorem flowDomain_iff (p : ℂ × ℂ) :
    p ∈ flowDomain ↔ ‖p.1‖ < lambdaRadius ∧ ‖p.2‖ < initialRadius := by
  simp [flowDomain, complexFlightDomain, mem_ball, dist_zero_right]

theorem isOpen_flowDomain : IsOpen flowDomain := isOpen_complexFlightDomain _ _

theorem pathRadius_lt_tube : pathRadius < (tubeQ : ℝ) := by
  norm_num [pathRadius, tubeQ]

theorem pathRadius_pos : 0 < pathRadius := by norm_num [pathRadius,tubeQ]

theorem fieldBound_nonneg : 0 ≤ fieldBound := by norm_num [fieldBound]

theorem norm_angleScale_lt : ‖angleScale‖ < 8 := by
  rw [angleScale, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith [Real.pi_lt_four]

theorem picard_invariance_margin :
    initialRadius + ‖angleScale‖*lambdaRadius*fieldBound < pathRadius := by
  calc
    _ ≤ initialRadius + 8*lambdaRadius*fieldBound := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right norm_angleScale_lt.le (show 0 ≤ lambdaRadius by norm_num [lambdaRadius]))
        fieldBound_nonneg)
    _ < _ := by norm_num [initialRadius, lambdaRadius, fieldBound, pathRadius,tubeQ]

theorem picard_contraction_margin :
    ‖angleScale‖*lambdaRadius*(fieldBound/((tubeQ : ℝ)-pathRadius)) < 1 := by
  calc
    _ ≤ 8*lambdaRadius*(fieldBound/((tubeQ : ℝ)-pathRadius)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right norm_angleScale_lt.le (show 0 ≤ lambdaRadius by norm_num [lambdaRadius]))
        (div_nonneg fieldBound_nonneg (sub_nonneg.mpr pathRadius_lt_tube.le))
    _ < _ := by norm_num [lambdaRadius,fieldBound,tubeQ,pathRadius]

theorem tubeField_analytic (t : Icc (0 : ℝ) 1) (l u : ℂ)
    (hl : ‖l‖ ≤ lambdaRadius) (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    AnalyticAt ℂ tubeField (turnAngle t,l,u) :=
  angularPhi_analyticAt (2*Real.pi*(t : ℝ)) hl hu

theorem tubeField_bound (t : Icc (0 : ℝ) 1) (l u : ℂ)
    (hl : ‖l‖ ≤ lambdaRadius) (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    ‖tubeField (turnAngle t,l,u)‖ ≤ fieldBound :=
  (angularPhi_bound (2*Real.pi*(t : ℝ)) hl hu).le

/-- Holomorphy here is Banach-space-valued holomorphy of the complete path,
not just at the final angle. -/
theorem exists_angularFlow :
    ∃ w : ℂ × ℂ → UnitPath ℂ, AnalyticOnNhd ℂ w flowDomain ∧
      ∀ p ∈ flowDomain, ‖w p‖ < pathRadius ∧
        complexPicardStep tubeField turnAngle angleScale (p,w p) = w p ∧
        ∀ v : UnitPath ℂ, ‖v‖ ≤ pathRadius →
          complexPicardStep tubeField turnAngle angleScale (p,v) = v → v = w p :=
  exists_quantitative_complexFlight (θ := turnAngle) (c := angleScale)
    (by norm_num [lambdaRadius]) (by norm_num [initialRadius]) fieldBound_nonneg
    picard_invariance_margin pathRadius_lt_tube picard_contraction_margin
    tubeField_analytic tubeField_bound

def angularFlow : ℂ × ℂ → UnitPath ℂ := Classical.choose exists_angularFlow

theorem angularFlow_analytic : AnalyticOnNhd ℂ angularFlow flowDomain :=
  (Classical.choose_spec exists_angularFlow).1

theorem angularFlow_norm {p : ℂ × ℂ} (hp : p ∈ flowDomain) :
    ‖angularFlow p‖ < pathRadius :=
  ((Classical.choose_spec exists_angularFlow).2 p hp).1

theorem angularFlow_fixed {p : ℂ × ℂ} (hp : p ∈ flowDomain) :
    complexPicardStep tubeField turnAngle angleScale (p,angularFlow p) = angularFlow p :=
  ((Classical.choose_spec exists_angularFlow).2 p hp).2.1

theorem angularFlow_unique {p : ℂ × ℂ} (hp : p ∈ flowDomain)
    (v : UnitPath ℂ) (hv : ‖v‖ ≤ pathRadius)
    (hfix : complexPicardStep tubeField turnAngle angleScale (p,v) = v) :
    v = angularFlow p :=
  ((Classical.choose_spec exists_angularFlow).2 p hp).2.2 v hv hfix

theorem angularFlow_in_tube {p : ℂ × ℂ} (hp : p ∈ flowDomain) (t : Icc (0 : ℝ) 1) :
    ‖angularFlow p t‖ < (tubeQ : ℝ) :=
  (norm_coe_le_norm _ _).trans_lt ((angularFlow_norm hp).trans pathRadius_lt_tube)

def flowQuotient (p : ℂ × ℂ) : UnitPath ℂ :=
  complexPathField tubeField turnAngle (p,angularFlow p)

private theorem field_on_flow {p : ℂ × ℂ} (hp : p ∈ flowDomain) (t : Icc (0 : ℝ) 1) :
    AnalyticAt ℂ tubeField (turnAngle t,p.1,angularFlow p t) :=
  tubeField_analytic t _ _ ((flowDomain_iff _).mp hp).1.le (angularFlow_in_tube hp t).le

theorem flowQuotient_apply {p : ℂ × ℂ} (hp : p ∈ flowDomain) (t : Icc (0 : ℝ) 1) :
    flowQuotient p t = angularPhi p.1 ((2*Real.pi*(t : ℝ) : ℝ) : ℂ) (angularFlow p t) :=
  complexPathField_apply (field_on_flow hp) t

theorem flowQuotient_analytic : AnalyticOnNhd ℂ flowQuotient flowDomain := by
  apply DifferentiableOn.analyticOnNhd_of_finiteDimensional _ isOpen_flowDomain
  intro p hp
  have h₁ := complexPathField_contDiffAt (q := (p,angularFlow p)) (field_on_flow hp)
  have h₂ : AnalyticAt ℂ (fun q : ℂ × ℂ => (q, angularFlow q)) p :=
    analyticAt_id.prod (angularFlow_analytic p hp)
  exact ((h₁.comp p h₂.contDiffAt).differentiableAt (by simp)).differentiableWithinAt

theorem flowQuotient_norm {p : ℂ × ℂ} (hp : p ∈ flowDomain) :
    ‖flowQuotient p‖ ≤ fieldBound := by
  apply (ContinuousMap.norm_le _ fieldBound_nonneg).2
  intro t
  rw [flowQuotient_apply hp]
  exact (angularPhi_bound _ ((flowDomain_iff _).mp hp).1.le
    (angularFlow_in_tube hp t).le).le

/-- The actual trajectory in the original angle, not the physical clock.
The extension outside the angle interval is used only to state the
within-interval derivatives at its endpoints. -/
def angularSolution (p : ℂ × ℂ) (θ : ℝ) : ℂ :=
  (angularFlow p).extend (θ/(2*Real.pi))

theorem angularSolution_in_tube {p : ℂ × ℂ} (hp : p ∈ flowDomain) (θ : ℝ) :
    ‖angularSolution p θ‖ < (tubeQ : ℝ) := angularFlow_in_tube hp _

theorem continuous_angularSolution (p : ℂ × ℂ) : Continuous (angularSolution p) :=
  (angularFlow p).continuous_extend.comp (by fun_prop)

theorem angularSolution_start {p : ℂ × ℂ} (hp : p ∈ flowDomain) :
    angularSolution p 0 = p.2 := by
  simpa only [angularSolution, zero_div] using
    (solution_of_complexPicardStep (field_on_flow hp) (angularFlow_fixed hp)).1

private theorem unitAngle_mem {θ : ℝ} (ht : θ ∈ Icc 0 (2*Real.pi)) :
    θ/(2*Real.pi) ∈ Icc (0 : ℝ) 1 := by
  exact ⟨div_nonneg ht.1 (by positivity),
    (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).2 (by simpa using ht.2)⟩

theorem angularSolution_equation {p : ℂ × ℂ} (hp : p ∈ flowDomain) {θ : ℝ}
    (ht : θ ∈ Icc 0 (2*Real.pi)) :
    HasDerivWithinAt (angularSolution p)
      (p.1*angularPhi p.1 θ (angularSolution p θ)) (Icc 0 (2*Real.pi)) θ := by
  have hunit := unitAngle_mem ht
  have hd := (solution_of_complexPicardStep (field_on_flow hp) (angularFlow_fixed hp)).2
    _ hunit
  have hT : (2*Real.pi : ℝ) ≠ 0 := by positivity
  rw [turnAngle.extend_of_mem hunit] at hd
  have hθ : turnAngle ⟨θ/(2*Real.pi),hunit⟩ = (θ : ℂ) := by
    change ((2*Real.pi*(θ/(2*Real.pi)) : ℝ) : ℂ) = _
    congr 1
    field_simp
  rw [hθ] at hd
  have hi := (hasDerivAt_id θ).div_const (2*Real.pi)
  have hh := hd.scomp θ hi.hasDerivWithinAt (fun _ hs => unitAngle_mem hs)
  apply hh.congr_deriv
  change (1/(2*Real.pi) : ℝ) • (angleScale*p.1*angularPhi p.1 θ (angularSolution p θ)) = _
  rw [one_div, Complex.real_smul, Complex.ofReal_inv, angleScale]
  have hTc : (((2*Real.pi : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hT
  field_simp [hTc]

/-- The actual normalized displacement, defined without division by
lambda. The following theorem identifies it with the difference quotient
of the actual angular flow for every nonzero lambda in the domain. -/
def normalizedDisplacement (p : ℂ × ℂ) : ℂ :=
  complexUnitIntegral (flowQuotient p) ⟨1,by simp⟩

theorem normalizedDisplacement_analytic : AnalyticOnNhd ℂ normalizedDisplacement flowDomain := by
  intro p hp
  let E : UnitPath ℂ →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ (⟨1,by simp⟩ : Icc (0 : ℝ) 1)
  exact ((E.comp complexUnitIntegral).analyticAt _).fun_comp_of_eq (flowQuotient_analytic p hp) rfl

theorem normalizedDisplacement_bound {p : ℂ × ℂ} (hp : p ∈ flowDomain) :
    ‖normalizedDisplacement p‖ ≤ fieldBound :=
  (norm_coe_le_norm _ _).trans ((norm_complexUnitIntegral_apply_le _).trans (flowQuotient_norm hp))

theorem angularSolution_endpoint {p : ℂ × ℂ} (hp : p ∈ flowDomain) :
    angularSolution p (2*Real.pi) = p.2 + angleScale*p.1*normalizedDisplacement p := by
  have ht : (2*Real.pi : ℝ) ≠ 0 := by positivity
  rw [angularSolution, div_self ht, UnitPath.extend_of_mem _ (by simp : (1:ℝ) ∈ Icc 0 1)]
  have hh := congrArg (fun w : UnitPath ℂ => w ⟨1,by simp⟩) (angularFlow_fixed hp)
  exact hh.symm

theorem normalizedDisplacement_eq_div {p : ℂ × ℂ} (hp : p ∈ flowDomain)
    (hl : p.1 ≠ 0) :
    normalizedDisplacement p = (angularSolution p (2*Real.pi)-p.2)/(angleScale*p.1) := by
  rw [angularSolution_endpoint hp, add_sub_cancel_left, mul_div_cancel_left₀]
  exact mul_ne_zero (by
    unfold angleScale
    exact_mod_cast (show (2*Real.pi : ℝ) ≠ 0 by positivity)) hl

theorem angularFlow_real {l u : ℝ} (hp : ((l : ℂ),(u : ℂ)) ∈ flowDomain) :
    ∀ t : Icc (0 : ℝ) 1, (angularFlow ((l : ℂ),(u : ℂ)) t).im = 0 := by
  apply complexPicard_fixed_real pathRadius_pos.le pathRadius_lt_tube fieldBound_nonneg
    picard_contraction_margin tubeField_analytic tubeField_bound
    ((flowDomain_iff _).mp hp).1.le (Complex.ofReal_im _) (Complex.ofReal_im _) (Complex.ofReal_im _)
    _ (angularFlow_norm hp).le (angularFlow_fixed hp)
  intro t z hz him
  have he : ((z.re : ℝ) : ℂ) = z := by apply Complex.ext <;> simp [him]
  have hreal : |z.re| ≤ (tubeQ : ℝ) := (Complex.abs_re_le_norm z).trans hz
  rw [← he]
  change (angularPhi (l : ℂ) ((2*Real.pi*(t : ℝ) : ℝ) : ℂ) (z.re : ℂ)).im = 0
  rw [angularPhi_real l _ hreal, Complex.ofReal_im]

theorem angularSolution_real {l u : ℝ} (hp : ((l : ℂ),(u : ℂ)) ∈ flowDomain) (θ : ℝ) :
    (angularSolution ((l : ℂ),(u : ℂ)) θ).im = 0 :=
  angularFlow_real hp _

theorem normalizedDisplacement_real {l u : ℝ} (hp : ((l : ℂ),(u : ℂ)) ∈ flowDomain) :
    (normalizedDisplacement ((l : ℂ),(u : ℂ))).im = 0 := by
  apply complexUnitIntegral_im_eq_zero
  intro t
  rw [flowQuotient_apply hp]
  let z := angularFlow ((l : ℂ),(u : ℂ)) t
  have hz : ((z.re : ℝ) : ℂ) = z := by
    apply Complex.ext
    · rfl
    · simpa [z] using (angularFlow_real hp t).symm
  have hreal : |z.re| ≤ (tubeQ : ℝ) := (Complex.abs_re_le_norm z).trans (angularFlow_in_tube hp t).le
  change (angularPhi (l : ℂ) ((2*Real.pi*(t : ℝ) : ℝ) : ℂ) z).im = 0
  rw [← hz, angularPhi_real l _ hreal, Complex.ofReal_im]

end SingleResidueQuartic.Finite24
