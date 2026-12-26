module

public import SingleResidueQuartic.LowerCycleIsolation
public import SingleResidueQuartic.LowerFieldRational
public import SingleResidueQuartic.ReturnBound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The actual physical lower family is in the very same genuine class
used by the R04 supremum. The reference annulus, section, marked data,
positive multiplier and actual return identity are supplied by the
constructed sheared field and R06/R07, not new representation assumptions. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open Set Filter Function MvPolynomial
open scoped Topology

theorem anglePoint_range (b : ℕ) {h : ℝ} (hh : 0 < h) :
    range (anglePoint b h) = {q | realEnergy b q=h} := by
  ext q
  constructor
  · rintro ⟨θ,rfl⟩
    exact anglePoint_energy b hh.le θ
  · intro hq
    have hnorm : ‖realCoordinate b q‖=Real.sqrt h := by
      apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [← Complex.normSq_eq_norm_sq,realCoordinate_normSq,Real.sq_sqrt hh.le]
      exact hq
    have hmem : realCoordinate b q∈Metric.sphere (0:ℂ) |Real.sqrt h| := by
      rw [Metric.mem_sphere,dist_zero_right,abs_of_nonneg (Real.sqrt_nonneg _),hnorm]
    rw [← range_circleMap] at hmem
    obtain ⟨θ,he⟩ := hmem
    refine ⟨θ,?_⟩
    apply (shearChart b).injective
    change realCoordinate b (anglePoint b h θ)=realCoordinate b q
    exact (anglePoint_coordinate b h θ).trans he

theorem regularAnnulus_connected {b : ℕ} {S : PlanePolynomial} {J : Set ℝ}
    (A : RegularAnnulus b S J) (hJ : IsConnected J) :
    IsOpen {q : ℝ × ℝ | realEnergy b q∈J} ∧ IsConnected {q : ℝ × ℝ | realEnergy b q∈J} := by
  have himage : (fun p : ℝ × ℝ => anglePoint b p.1 p.2) '' (J ×ˢ (univ : Set ℝ)) =
      {q : ℝ × ℝ | realEnergy b q∈J} := by
    ext q
    constructor
    · rintro ⟨⟨h,θ⟩,hp,rfl⟩
      change realEnergy b (anglePoint b h θ)∈J
      rw [anglePoint_energy b (A.positive hp.1).le]
      exact hp.1
    · intro hq
      change realEnergy b q∈J at hq
      have he : q∈range (anglePoint b (realEnergy b q)) := by
        rw [anglePoint_range b (A.positive hq)]
        rfl
      obtain ⟨θ,he⟩ := he
      exact ⟨(realEnergy b q,θ),⟨hq,mem_univ _⟩,he⟩
  exact ⟨A.open_set.preimage (continuous_realEnergy b),
    himage ▸ (hJ.prod isConnected_univ).image _ (continuous_anglePoint b).continuousOn⟩

theorem regularAnnulus_nonsingular {b D : ℕ} {μ : ℂ} {T S : PlanePolynomial} {J : Set ℝ}
    (A : RegularAnnulus b S J) {q : ℝ × ℝ} (hq : realEnergy b q∈J) :
    physicalField b D μ T S 0 q≠0 ∧
      (evalPhysical (pderiv 0 (shearedEnergy b)) q≠0 ∨ evalPhysical (pderiv 1 (shearedEnergy b)) q≠0) := by
  have hs : 0<speedFactor S q := Complex.normSq_pos.mpr (A.denominator q hq)
  have hp : 0<realEnergy b q := A.positive hq
  obtain ⟨hx,hv⟩ := physicalField_flat b D μ T S 0 q
  simp only [zero_mul,add_zero,sub_zero,zero_pow (by decide : (2:ℕ)≠0)] at hx hv
  constructor
  · intro hn
    rw [hn] at hx hv
    simp only [Prod.fst_zero,Prod.snd_zero,mul_zero,sub_zero] at hx hv
    have hx0 : q.1=0 := (mul_eq_zero.mp hv.symm).resolve_left (by positivity)
    have hv0 : flatVReal b q=0 := (mul_eq_zero.mp hx.symm).resolve_left (by linarith)
    simp [realEnergy,hx0,hv0] at hp
  · obtain ⟨h₀,h₁⟩ := energy_partials_real b q
    by_cases h : flatVReal b q=0
    · left
      have hx : q.1≠0 := by
        intro he
        simp [realEnergy,he,h] at hp
      rw [h₀,h,mul_zero,sub_zero]
      exact_mod_cast (mul_ne_zero (by norm_num : (2:ℝ)≠0) hx)
    · right
      rw [h₁]
      exact_mod_cast (mul_ne_zero (by norm_num : (2:ℝ)≠0) h)

/-- H is a polynomial first integral of the unperturbed physical field,
in the pointwise differential sense on the whole real plane. -/
theorem realEnergy_firstIntegral (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (q : ℝ × ℝ) :
    fderiv ℝ (realEnergy b) q (physicalField b D μ T S 0 q)=0 := by
  let v := physicalField b D μ T S 0 q
  let γ := fun t : ℝ => q+t•v
  have hg0 : γ 0=q := by simp [γ]
  have hg : HasDerivAt γ v 0 := by
    simpa only [one_smul,id_eq,γ] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q
  have hd : HasDerivAt γ (physicalField b D μ T S 0 (γ 0)) 0 := hg0.symm ▸ hg
  have h := hasDerivAt_energy_of_field hd
  have h' := (analyticAt_realEnergy b q).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg hg0.symm
  simpa only [zero_mul,Function.comp_def] using h'.unique h

theorem referenceOrbit_range (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) {h : ℝ} (hh : 0<h)
    (hs : ∀ q, realEnergy b q=h → evalPhysical S q≠0) :
    range (referenceOrbit b D μ T S hh hs).path={q | realEnergy b q=h} := by
  rw [← anglePoint_range b hh]
  change range (anglePoint b h ∘ (referenceClock b S hh hs).phase) = _
  exact (referenceClock b S hh hs).phase.surjective.range_comp _

namespace OvalLift

variable {D m : ℕ} (L : OvalLift (D/14) m)

theorem physicalResidue_eq_U_div_V (hD : 28≤D) {η : ℝ} (he : η≠0) {h : ℝ}
    (hv : L.Valid (η,(h-1)/η)) :
    evalPlane (polynomialNumerator (differentialCoefficient (D/14) (L.T η) 0)
      (differentialCoefficient (D/14) (L.T η) 1) (shearedEnergy (D/14))) (L.physicalMark η h) /
    evalPlane (polynomialDenominator (L.S η) (shearedEnergy (D/14))) (L.physicalMark η h) =
      L.physicalResidue η h := by
  have hb : 2≤D/14 := by omega
  have hformula : L.physicalResidue η h=L.residue (η,(h-1)/η) :=
    (L.physicalOvalMark hb he hv).residue
  exact (L.physicalResidue_eq_polynomial hb he hv).trans hformula.symm

/-- Construct a member of Definition 1.1 on the R06 marked interval,
using the ACTUAL field coefficients and the proved first-variation identity. -/
def returnFamily (hD : 28≤D) (μ : ℂ) (hμ : μ≠0) (η : ℝ) (he : η≠0)
    (hT : (L.T η).totalDegree≤6*(D/14)) (hS : (L.S η).totalDegree≤6*(D/14))
    (J : Set ℝ) (hJ : IsOpen J) (hconn : IsPreconnected J)
    (a c : ℝ) (hac : a<c) (hI : Icc a c⊆J)
    (hv : ∀ h∈J, L.Valid (η,(h-1)/η))
    (hne : ∃ h∈J, (μ*L.physicalResidue η h).re≠0) : ResidueReturnFamily D := by
  let b := D/14
  have hb : 2≤b := by dsimp [b]; omega
  have hAnn := L.regularAnnulus hb he hJ hv
  have hd (e : ℝ) := physicalField_degree hD μ hT hS e
  have hdegree : ∀ e, (physicalFieldX b D μ (L.T η) (L.S η) e).totalDegree≤D ∧
      (physicalFieldY b D μ (L.T η) (L.S η) e).totalDegree≤D := fun e => ⟨(hd e).1,(hd e).2.1⟩
  have henergy (h : ℝ) : movingEnergy (η,(h-1)/η)=h := by
    unfold movingEnergy
    field_simp
    ring
  have hvar (h : ℝ) (hh : h∈J) := L.actual_firstVariation_eq_residue hb D μ he hJ hv hdegree hh
  refine {
    fieldX := physicalFieldX b D μ (L.T η) (L.S η)
    fieldY := physicalFieldY b D μ (L.T η) (L.S η)
    fieldX_degree := fun e => (hdegree e).1
    fieldY_degree := fun e => (hdegree e).2
    fieldX_analytic := fun d => (physicalField_coeff_analytic b D μ (L.T η) (L.S η) d).1
    fieldY_analytic := fun d => (physicalField_coeff_analytic b D μ (L.T η) (L.S η) d).2
    launch := realLaunch b
    sectionLabels := J
    section_open := hJ
    launch_analytic := fun h hh => analyticAt_realLaunch b (hAnn.positive hh)
    left := a
    right := c
    interval_pos := hac
    J := J
    J_open := hJ
    J_connected := hconn
    interval_subset := hI
    J_section := Subset.rfl
    P := differentialCoefficient b (L.T η) 0
    Q := differentialCoefficient b (L.T η) 1
    S := L.S η
    H := shearedEnergy b
    P_degree := (differentialCoefficient_degree hb hT 0).trans (by dsimp [b]; omega)
    Q_degree := (differentialCoefficient_degree hb hT 1).trans (by dsimp [b]; omega)
    S_degree := hS.trans (by omega)
    H_degree := (shearedEnergy_degree hb).trans_le (by dsimp [b]; omega)
    H_real := conjugate_shearedEnergy b
    launch_energy := ?_
    orbit := ?_
    μ := μ
    μ_ne_zero := hμ
    c := 0
    z := L.physicalMark η
    u := fun _ => 2*Real.pi
    z_analytic := ?_
    u_analytic := fun _ _ => analyticAt_const
    u_pos := fun _ _ => Real.two_pi_pos
    mark := ?_
    representation := ?_
    variation_ne_zero := ?_
  }
  · intro h hh
    rw [realEnergy_eq]
    exact launch_energy b (hAnn.positive hh).le
  · intro h hh
    rw [realEnergy_eq]
    exact referenceOrbit b D μ (L.T η) (L.S η) (hAnn.positive hh) (hAnn.nonzero_on_level hh)
  · intro h hh
    have hm := (L.physicalOvalMark hb he (hv h hh)).analyticMark
    rw [henergy] at hm
    exact hm
  · intro h hh
    have hm := L.physicalOvalMark hb he (hv h hh)
    have heq := hm.energy
    rw [henergy] at heq
    exact ⟨hm.zero,heq,hm.transverse⟩
  · intro h hh
    rw [realEnergy_eq]
    change firstVariation (shearedReturn b D μ (L.T η) (L.S η) J) h =
      2*Real.pi*realResidueLevel
        (normalizedNumerator μ (differentialCoefficient b (L.T η) 0) (differentialCoefficient b (L.T η) 1)
          (shearedEnergy b)) (polynomialDenominator (L.S η) (shearedEnergy b)) 0 (L.physicalMark η h)
    rw [hvar h hh]
    congr 1
    unfold realResidueLevel normalizedNumerator
    rw [sub_zero]
    have heval : ∀ (U : PlanePolynomial), evalPlane (C μ*U) (L.physicalMark η h) =
        μ*evalPlane U (L.physicalMark η h) := fun _ => by simp [evalPlane]
    rw [heval,mul_div_assoc,L.physicalResidue_eq_U_div_V hD he (hv h hh)]
  · obtain ⟨h,hh,hn⟩ := hne
    refine ⟨h,hh,?_⟩
    rw [realEnergy_eq]
    change firstVariation (shearedReturn b D μ (L.T η) (L.S η) J) h ≠ 0
    rw [hvar h hh]
    exact mul_ne_zero Real.two_pi_pos.ne' hn

theorem returnFamily_genuine (hD : 28≤D) (μ : ℂ) (hμ : μ≠0) (η : ℝ) (he : η≠0)
    (hT : (L.T η).totalDegree≤6*(D/14)) (hS : (L.S η).totalDegree≤6*(D/14))
    (J : Set ℝ) (hJ : IsOpen J) (hconn : IsPreconnected J)
    (a c : ℝ) (hac : a<c) (hI : Icc a c⊆J)
    (hv : ∀ h∈J, L.Valid (η,(h-1)/η))
    (hne : ∃ h∈J, (μ*L.physicalResidue η h).re≠0) :
    (L.returnFamily hD μ hμ η he hT hS J hJ hconn a c hac hI hv hne).Genuine := by
  intro h hh
  change evalPlane (polynomialNumerator (differentialCoefficient (D/14) (L.T η) 0)
      (differentialCoefficient (D/14) (L.T η) 1) (shearedEnergy (D/14))) (L.physicalMark η h) /
    evalPlane (polynomialDenominator (L.S η) (shearedEnergy (D/14))) (L.physicalMark η h) ≠ 0
  have hh' : h∈J := hh
  have hformula : L.physicalResidue η h = L.residue (η,(h-1)/η) :=
    (L.physicalOvalMark (by omega : 2≤D/14) he (hv h hh')).residue
  exact fun hn => L.residue_ne_zero (hv h hh') (hformula.symm.trans
    ((L.physicalResidue_eq_U_div_V hD he (hv h hh')).symm.trans hn))

theorem returnFamily_ret (hD : 28≤D) (μ : ℂ) (hμ : μ≠0) (η : ℝ) (he : η≠0)
    (hT : (L.T η).totalDegree≤6*(D/14)) (hS : (L.S η).totalDegree≤6*(D/14))
    (J : Set ℝ) (hJ : IsOpen J) (hconn : IsPreconnected J)
    (a c : ℝ) (hac : a<c) (hI : Icc a c⊆J)
    (hv : ∀ h∈J, L.Valid (η,(h-1)/η))
    (hne : ∃ h∈J, (μ*L.physicalResidue η h).re≠0) :
    (L.returnFamily hD μ hμ η he hT hS J hJ hconn a c hac hI hv hne).ret =
      shearedReturn (D/14) D μ (L.T η) (L.S η) J := by
  change actualEnergyReturn (physicalField (D/14) D μ (L.T η) (L.S η)) (realLaunch (D/14))
    (realLaunch (D/14) '' J) (polynomialEnergy (shearedEnergy (D/14))) = _
  rw [realEnergy_eq]
  rfl

end OvalLift
end SingleResidueQuartic.Lower
