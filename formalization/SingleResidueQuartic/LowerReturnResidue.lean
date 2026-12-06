module

public import SingleResidueQuartic.LowerActualReturn
public import SingleResidueQuartic.LowerMovingWitness
public import TauCeti.Analysis.Contour.Residue.Theorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The contour and residue of the actual first variation

The contour is the normalized unit circle of R06. All its points are the
real sheared oval, and its positive parametrization has derivative iζ.
The extended differential is used at the puncture (not the total value
of the pullback there). Its unique interior pole gives exactly 2π times
the real weighted physical residue.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open Filter Set Metric Polynomial
open scoped Topology Polynomial

theorem circleMap_unit_norm (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by
  rw [norm_circleMap_zero,abs_one]

theorem circleMap_unit_ne_zero (θ : ℝ) : circleMap 0 1 θ ≠ 0 :=
  fun h => by simpa [h] using circleMap_unit_norm θ

theorem fiberPoint_anglePoint (b : ℕ) (h θ : ℝ) :
    fiberPoint b (Real.sqrt h : ℂ) (circleMap 0 1 θ) = realPoint (anglePoint b h θ) := by
  rw [fiberPoint_real b _ (circleMap_unit_norm θ)]
  have hr : (circleMap 0 1 θ).re = Real.cos θ := by
    rw [circleMap_zero]
    simp [Complex.exp_mul_I,Complex.mul_re,Complex.cos_ofReal_re]
  have hi : (circleMap 0 1 θ).im = Real.sin θ := by
    rw [circleMap_zero]
    simp [Complex.exp_mul_I,Complex.mul_im,Complex.sin_ofReal_re]
  rw [hr,hi]
  rfl

theorem anglePoint_coordinate_unit (b : ℕ) (h θ : ℝ) :
    realCoordinate b (anglePoint b h θ) = (Real.sqrt h : ℂ)*circleMap 0 1 θ := by
  rw [anglePoint_coordinate,circleMap_zero,circleMap_zero]
  simp

namespace OvalLift

variable {b m : ℕ} (L : OvalLift b m)

/-- The holomorphic extension at the puncture, as an actual rational
function of the normalized fiber coordinate. -/
def clearedDifferential (p : ℝ × ℝ) (z : ℂ) : ℂ :=
  (movingRadius p : ℂ)*(L.numerator p).eval z/(L.denominator p).eval z

theorem clearedDifferential_residue {p : ℝ × ℝ} (h : L.Valid p) :
    TauCeti.Contour.residue (L.clearedDifferential p) (L.root p) = L.residue p := by
  have ha : AnalyticAt ℂ (fun z => (movingRadius p : ℂ)*(L.numerator p).eval z) (L.root p) :=
    analyticAt_const.fun_mul (AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) _ _ (mem_univ _))
  have hd : AnalyticAt ℂ (fun z => (L.denominator p).eval z) (L.root p) :=
    AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) _ _ (mem_univ _)
  change TauCeti.Contour.residue (fun z => (movingRadius p : ℂ)*(L.numerator p).eval z/(L.denominator p).eval z) (L.root p) = _
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero ha hd h.disk.zero
      (by rw [((L.denominator p).hasDerivAt _).deriv]; exact h.disk.simple),
    ((L.denominator p).hasDerivAt _).deriv]
  rfl

theorem clearedDifferential_analytic {p : ℝ × ℝ} (h : L.Valid p) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hn : z ≠ L.root p) : AnalyticAt ℂ (L.clearedDifferential p) z := by
  have ha : AnalyticAt ℂ (fun z => (movingRadius p : ℂ)*(L.numerator p).eval z) z :=
    analyticAt_const.fun_mul (AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) _ _ (mem_univ _))
  have hd : AnalyticAt ℂ (fun z => (L.denominator p).eval z) z :=
    AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) _ _ (mem_univ _)
  exact ha.div hd (fun h0 => hn (h.disk.unique z hz h0))

theorem clearedDifferential_meromorphic (p : ℝ × ℝ) (z : ℂ) :
    MeromorphicAt (L.clearedDifferential p) z := by
  have ha : AnalyticAt ℂ (fun z => (movingRadius p : ℂ)*(L.numerator p).eval z) z :=
    analyticAt_const.fun_mul (AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) _ _ (mem_univ _))
  have hd : AnalyticAt ℂ (fun z => (L.denominator p).eval z) z :=
    AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) _ _ (mem_univ _)
  exact ha.meromorphicAt.div hd.meromorphicAt

/-- Single-pole contour identity with the positive orientation in the
normalized disk and the actual physical residue (including the radius). -/
theorem circleIntegral_clearedDifferential (μ : ℂ) {p : ℝ × ℝ} (h : L.Valid p) :
    circleIntegral (fun z => μ*L.clearedDifferential p z) 0 1 =
      2*(Real.pi : ℂ)*Complex.I*(μ*L.residue p) := by
  have hm : MeromorphicAt (fun z => μ*L.clearedDifferential p z) (L.root p) :=
    (show AnalyticAt ℂ (fun _ : ℂ => μ) (L.root p) from analyticAt_const).meromorphicAt.mul
      (L.clearedDifferential_meromorphic p _)
  rw [TauCeti.Contour.circleIntegral_eq_residue
    (z₀:=L.root p) (by simpa only [mem_ball,dist_zero_right] using h.disk.inside)
    hm ?_,
    TauCeti.Contour.residue_const_mul,L.clearedDifferential_residue h]
  intro z hz hn
  exact analyticAt_const.fun_mul (L.clearedDifferential_analytic h
    (by simpa only [mem_closedBall,dist_zero_right] using hz) hn)

theorem contour_integrand_eq (hb : 2 ≤ b) (μ : ℂ) {p : ℝ × ℝ} (he : p.1 ≠ 0)
    (h : L.Valid p) (θ : ℝ) :
    deriv (circleMap 0 1) θ * (μ*L.clearedDifferential p (circleMap 0 1 θ)) =
      Complex.I*(μ*evalPhysical (L.T p.1) (anglePoint b (movingEnergy p) θ)*
        realCoordinate b (anglePoint b (movingEnergy p) θ) /
        evalPhysical (L.S p.1) (anglePoint b (movingEnergy p) θ)) := by
  let z := circleMap 0 1 θ
  let q := anglePoint b (movingEnergy p) θ
  have hz : z ≠ 0 := circleMap_unit_ne_zero θ
  have hn : evalPhysical (L.S p.1) q ≠ 0 :=
    (L.physicalOvalMark hb he h).real_no_zero q.1 q.2 (anglePoint_energy b h.positive.le θ)
  obtain ⟨hA,hB⟩ := L.eval_cleared hb he h.positive hz
  have hpoint : fiberPoint b (movingRadius p : ℂ) z=realPoint q :=
    fiberPoint_anglePoint b (movingEnergy p) θ
  rw [hpoint] at hA hB
  change (L.numerator p).eval z=z^m*evalPhysical (L.T p.1) q at hA
  change (L.denominator p).eval z=z^m*evalPhysical (L.S p.1) q at hB
  rw [deriv_circleMap]
  change z*Complex.I*(μ*L.clearedDifferential p z) =
    Complex.I*(μ*evalPhysical (L.T p.1) q*realCoordinate b q/evalPhysical (L.S p.1) q)
  rw [clearedDifferential,hA,hB,anglePoint_coordinate_unit]
  change _ = Complex.I*(μ*evalPhysical (L.T p.1) q*((movingRadius p : ℂ)*z)/evalPhysical (L.S p.1) q)
  field_simp [pow_ne_zero m hz,hn]

/-- The imaginary part of the full physical contour, not a stationary
circle residue treated as a variation. -/
theorem angularVariation_eq_contour (hb : 2 ≤ b) (μ : ℂ) {p : ℝ × ℝ}
    (he : p.1 ≠ 0) (h : L.Valid p) :
    angularVariation b μ (L.T p.1) (L.S p.1) (movingEnergy p) =
      (circleIntegral (fun z => μ*L.clearedDifferential p z) 0 1).im := by
  let F := fun θ => deriv (circleMap 0 1) θ*(μ*L.clearedDifferential p (circleMap 0 1 θ))
  have hf : Continuous F := by
    have hc : Continuous (circleMap 0 1) := continuous_circleMap _ _
    have hd : Continuous (fun θ => deriv (circleMap 0 1) θ) := by
      simp only [deriv_circleMap]
      exact hc.mul continuous_const
    have hG : Continuous (fun θ => L.clearedDifferential p (circleMap 0 1 θ)) := by
      apply continuous_iff_continuousAt.mpr
      intro θ
      have hz : ‖circleMap 0 1 θ‖ = 1 := circleMap_unit_norm θ
      exact (L.clearedDifferential_analytic h hz.le (fun he => h.disk.inside.ne (he ▸ hz))).continuousAt.comp
        hc.continuousAt
    exact hd.mul (continuous_const.mul hG)
  have hi := Complex.imCLM.intervalIntegral_comp_comm (a:=0) (b:=2*Real.pi) (hf.intervalIntegrable (μ:=MeasureTheory.volume) _ _)
  change (∫ θ in 0..2*Real.pi,(F θ).im) = (∫ θ in 0..2*Real.pi,F θ).im at hi
  change angularVariation b μ (L.T p.1) (L.S p.1) (movingEnergy p) = (∫ θ in 0..2*Real.pi,F θ).im
  rw [← hi,angularVariation]
  apply intervalIntegral.integral_congr
  intro θ _
  change (μ*evalPhysical (L.T p.1) (anglePoint b (movingEnergy p) θ)*
      realCoordinate b (anglePoint b (movingEnergy p) θ) /
      evalPhysical (L.S p.1) (anglePoint b (movingEnergy p) θ)).re = (F θ).im
  rw [show F θ = _ from L.contour_integrand_eq hb μ he h θ]
  simp [Complex.mul_im]

theorem angularVariation_eq_residue (hb : 2 ≤ b) (μ : ℂ) {p : ℝ × ℝ}
    (he : p.1 ≠ 0) (h : L.Valid p) :
    angularVariation b μ (L.T p.1) (L.S p.1) (movingEnergy p) = 2*Real.pi*(μ*L.residue p).re := by
  rw [L.angularVariation_eq_contour hb μ he h,L.circleIntegral_clearedDifferential μ h]
  simp [Complex.mul_im,Complex.mul_re]

/-- Identify the same marked-fiber residue with the physical polynomial
U/V used in the genuine return class and its upper bound. -/
theorem physicalResidue_eq_polynomial (hb : 2 ≤ b) {p : ℝ × ℝ}
    (he : p.1 ≠ 0) (h : L.Valid p) :
    let P := differentialCoefficient b (L.T p.1) 0
    let Q := differentialCoefficient b (L.T p.1) 1
    evalPlane (polynomialNumerator P Q (shearedEnergy b)) (L.mark p) /
      evalPlane (polynomialDenominator (L.S p.1) (shearedEnergy b)) (L.mark p) = L.residue p := by
  let γ := fiberPoint b (movingRadius p : ℂ)
  let a := L.root p
  let P := differentialCoefficient b (L.T p.1) 0
  let Q := differentialCoefficient b (L.T p.1) 1
  have mark := L.physicalOvalMark hb he h
  have ha : a ≠ 0 := h.disk.notCenter
  have hlevel : (evalPlane (shearedEnergy b) ∘ γ) =ᶠ[𝓝 a] fun _ => evalPlane (shearedEnergy b) (γ a) := by
    filter_upwards [isOpen_ne.mem_nhds ha] with z hz
    exact (fiberPoint_coordinates b _ hz).1.trans (fiberPoint_coordinates b _ ha).1.symm
  have f := (marked_fiber_residue (analyticAt_fiberPoint b _ ha) mark.regularCoordinate
    (analyticAt_evalPlane P _) (analyticAt_evalPlane Q _) (analyticAt_evalPlane (L.S p.1) _)
    (analyticAt_evalPlane (shearedEnergy b) _) mark.zero hlevel
    (eval_polynomialDenominator _ _ _ ▸ mark.transverse)).2.1
  rw [← eval_polynomialNumerator,← eval_polynomialDenominator] at f
  exact f.symm.trans mark.residue

/-- One exact positive-energy open interval of the physical marked family. -/
theorem regularAnnulus {η : ℝ} {J : Set ℝ} (hb : 2 ≤ b) (he : η ≠ 0) (hJ : IsOpen J)
    (h : ∀ u ∈ J, L.Valid (η,(u-1)/η)) :
    RegularAnnulus b (L.S η) J := by
  have hE (u : ℝ) : movingEnergy (η,(u-1)/η)=u := by
    unfold movingEnergy
    field_simp
    ring
  refine ⟨hJ,fun u hu => ?_,fun q hq => ?_⟩
  · have hp := (h u hu).positive
    rwa [hE u] at hp
  · have mark := L.physicalOvalMark hb he (h _ hq)
    exact mark.real_no_zero q.1 q.2 (by rw [hE]; rfl)

/-- The frozen §5 identity for the actual return on the full open
representation interval. The hypotheses are the proved moving-fiber
conditions and polynomial degree caps, not a return-map identity. -/
theorem actual_firstVariation_eq_residue (hb : 2 ≤ b) (D : ℕ) (μ : ℂ)
    {η : ℝ} (he : η ≠ 0) {J : Set ℝ} (hJ : IsOpen J)
    (h : ∀ u ∈ J, L.Valid (η,(u-1)/η))
    (hdegree : ∀ e, (physicalFieldX b D μ (L.T η) (L.S η) e).totalDegree ≤ D ∧
      (physicalFieldY b D μ (L.T η) (L.S η) e).totalDegree ≤ D) {u : ℝ} (hu : u ∈ J) :
    firstVariation (shearedReturn b D μ (L.T η) (L.S η) J) u =
      2*Real.pi*(μ*L.physicalResidue η u).re := by
  have hAnn := L.regularAnnulus hb he hJ h
  obtain ⟨R⟩ := exists_shearedReturnGerm (μ:=μ) (D:=D) (T:=L.T η) hAnn hdegree hu
  have hE : movingEnergy (η,(u-1)/η)=u := by
    unfold movingEnergy
    field_simp
    ring
  rw [R.firstVariation_eq_integral hAnn hu,← hE]
  change angularVariation b μ (L.T η) (L.S η) (movingEnergy (η,(u-1)/η)) =
    2*Real.pi*(μ*L.physicalResidue η (movingEnergy (η,(u-1)/η))).re
  rw [L.angularVariation_eq_residue hb μ he (h u hu),hE]
  have hm := (L.physicalOvalMark hb he (h u hu)).residue
  rw [physicalResidue,hm]

end OvalLift

end SingleResidueQuartic.Lower
