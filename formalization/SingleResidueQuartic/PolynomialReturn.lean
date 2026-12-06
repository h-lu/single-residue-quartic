module

public import SingleResidueQuartic.PolynomialFlight
public import SingleResidueQuartic.PolynomialResidue
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Discharge the local analytic return interface for the paper's polynomial
family and energy-parametrized section, using reference periodic ODE solutions.
An orbit supplies a compact reference segment; neither analytic dependence on
nearby trajectories nor an analytic local section equation is assumed. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Filter Set
open scoped Topology ContDiff

/-- The energy of a real phase point for a polynomial with real coefficients. -/
def polynomialEnergy (H : PlanePolynomial) (x : ℝ × ℝ) : ℝ :=
  (evalPlane H ((x.1 : ℂ), (x.2 : ℂ))).re

theorem analyticAt_polynomialEnergy (H : PlanePolynomial) (x : ℝ × ℝ) :
    AnalyticAt ℝ (polynomialEnergy H) x := by
  let inc : (ℝ × ℝ) →L[ℝ] Plane := Complex.ofRealCLM.prodMap Complex.ofRealCLM
  have hH : AnalyticAt ℝ (evalPlane H) (inc x) := (analyticAt_evalPlane H (inc x)).restrictScalars
  exact (Complex.reCLM.analyticAt _).fun_comp_of_eq (hH.comp (inc.analyticAt x)) rfl

set_option maxHeartbeats 450000 in
/-- The transverse direction and the energy derivative along the section
give a local analytic height vanishing precisely on the section. -/
theorem exists_analytic_sectionHeight {launch : ℝ → ℝ × ℝ} {energy : (ℝ × ℝ) → ℝ}
    {J : Set ℝ} {h : ℝ} {v : ℝ × ℝ} (hJ : IsOpen J) (hh : h ∈ J)
    (hL : AnalyticAt ℝ launch h) (hE : AnalyticAt ℝ energy (launch h))
    (hparam : ∀ x ∈ J, energy (launch x) = x)
    (hv : v ≠ 0) (hvE : fderiv ℝ energy (launch h) v = 0) :
    ∃ height : (ℝ × ℝ) → ℝ, AnalyticAt ℝ height (launch h) ∧
      (∀ᶠ x in 𝓝 (launch h), x ∈ launch '' J ↔ height x = 0) ∧
      fderiv ℝ height (launch h) v = 1 := by
  let d := deriv launch h
  have heq : (energy ∘ launch) =ᶠ[𝓝 h] id :=
    Filter.Eventually.mono (hJ.mem_nhds hh) (fun x hx => hparam x hx)
  have hdE : fderiv ℝ energy (launch h) d = 1 := by
    rw [← (hE.differentiableAt.hasFDerivAt.comp_hasDerivAt h hL.differentiableAt.hasDerivAt).deriv,
      heq.deriv_eq]
    simp
  let L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight d + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v
  have hLinj : Function.Injective L := (injective_iff_map_eq_zero _).2 (by
    rintro ⟨r, s⟩ hs
    change r • d + s • v = 0 at hs
    have hr : r = 0 := by
      simpa only [map_add, map_smul, hdE, hvE, smul_eq_mul, mul_one, mul_zero, add_zero, map_zero]
        using congrArg (fderiv ℝ energy (launch h)) hs
    have hs0 : s = 0 := by
      rw [hr, zero_smul, zero_add, smul_eq_zero] at hs
      exact hs.resolve_right hv
    exact Prod.ext hr hs0)
  let D := (LinearEquiv.ofInjectiveEndo L.toLinearMap hLinj).toContinuousLinearEquiv
  let F := fun p : ℝ × ℝ => launch p.1 + p.2 • v
  have hF0 : F (h, 0) = launch h := by simp [F]
  have hF : ContDiffAt ℝ ω F (h, 0) := by
    have ha : AnalyticAt ℝ (fun p : ℝ × ℝ => launch p.1) (h, 0) :=
      hL.fun_comp_of_eq analyticAt_fst rfl
    exact (ha.fun_add (analyticAt_snd.fun_smul analyticAt_const)).contDiffAt
  have hFD : HasFDerivAt F (D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (h, 0) := by
    exact (hL.differentiableAt.hasDerivAt.hasFDerivAt.comp (h, 0)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).add
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v).hasFDerivAt
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  let inv := hF.localInverse hFD hω
  have hi : inv (launch h) = (h, 0) := hF0 ▸ hF.localInverse_apply_image hFD hω
  have ha : AnalyticAt ℝ inv (launch h) := hF0 ▸ (hF.to_localInverse hFD hω).analyticAt
  have hl : ∀ᶠ p in 𝓝 (h, (0 : ℝ)), inv (F p) = p :=
    (hF.hasStrictFDerivAt hFD hω).eventually_left_inverse
  have hr : ∀ᶠ x in 𝓝 (launch h), F (inv x) = x := by
    rw [← hF0]
    exact (hF.hasStrictFDerivAt hFD hω).eventually_right_inverse
  let height := fun x : ℝ × ℝ => (inv x).2
  have hheight : AnalyticAt ℝ height (launch h) := analyticAt_snd.comp ha
  have hJnear : ∀ᶠ x in 𝓝 (launch h), (inv x).1 ∈ J := by
    have hat : ContinuousAt (fun x => (inv x).1) (launch h) := continuous_fst.continuousAt.comp ha.continuousAt
    have hm : (inv (launch h)).1 ∈ J := by rw [hi]; exact hh
    exact hat.eventually (hJ.mem_nhds hm)
  have hl' : ∀ᶠ r in 𝓝 h, inv (launch r) = (r, (0 : ℝ)) := by
    have hinc : Tendsto (fun r : ℝ => (r, (0 : ℝ))) (𝓝 h) (𝓝 (h, 0)) :=
      continuousAt_id.prodMk continuousAt_const
    exact (hinc.eventually hl).mono (fun r hr => by simpa only [F, zero_smul, add_zero] using hr)
  have heNear : ∀ᶠ x in 𝓝 (launch h), inv (launch (energy x)) = (energy x, (0 : ℝ)) :=
    hE.continuousAt.eventually (hparam h hh ▸ hl')
  have hchart : ∀ᶠ x in 𝓝 (launch h), x ∈ launch '' J ↔ height x = 0 := by
    filter_upwards [hr, hJnear, heNear] with x hright hxJ hxleft
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [hparam s hs] at hxleft
      exact congrArg Prod.snd hxleft
    · intro hz
      refine ⟨(inv x).1, hxJ, ?_⟩
      simpa only [F, show (inv x).2 = 0 from hz, zero_smul, add_zero] using hright
  have hline : (fun s : ℝ => height (launch h + s • v)) =ᶠ[𝓝 0] id := by
    have hinc : Tendsto (fun s : ℝ => (h, s)) (𝓝 0) (𝓝 (h, 0)) :=
      continuousAt_const.prodMk continuousAt_id
    exact (hinc.eventually hl).mono (fun _ hs => congrArg Prod.snd hs)
  have hdline : HasDerivAt (fun s : ℝ => launch h + s • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (launch h)
  have hdheight := hheight.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hdline
    (by simp : launch h = launch h + (0 : ℝ) • v)
  refine ⟨height, hheight, hchart, ?_⟩
  rw [← hdheight.deriv]
  simpa only [Function.comp_def, deriv_id] using hline.deriv_eq

/-- Reference data for one regular periodic orbit. The period is the first
positive return to its starting phase, and the orbit stays on its energy
level. This describes only the unperturbed field. -/
structure ReferenceEnergyOrbit (V : (ℝ × ℝ) → ℝ × ℝ) (energy : (ℝ × ℝ) → ℝ)
    (point : ℝ × ℝ) (h : ℝ) where
  period : ℝ
  path : ℝ → ℝ × ℝ
  period_pos : 0 < period
  solves : IsIntegralCurve path (fun _ => V)
  start : path 0 = point
  closed : path period = point
  level : ∀ t ∈ Icc 0 period, energy (path t) = h
  no_early_return : ∀ t ∈ Ioo 0 period, path t ≠ point
  nonsingular : V point ≠ 0

set_option maxHeartbeats 650000 in
/-- Construct the actual-return input from the mathematical data of a
polynomial family, an energy section, and the regular reference orbit.
In particular no first return or analytic flight of the perturbed field is
assumed. -/
theorem exists_polynomial_transverseEnergyFlight {D : ℕ} {P Q : ℝ → RealPlanePolynomial}
    (hPdeg : ∀ e, (P e).totalDegree ≤ D) (hQdeg : ∀ e, (Q e).totalDegree ≤ D)
    (hP : ∀ m, AnalyticAt ℝ (fun e => (P e).coeff m) 0)
    (hQ : ∀ m, AnalyticAt ℝ (fun e => (Q e).coeff m) 0)
    {H : PlanePolynomial} {launch : ℝ → ℝ × ℝ} {J : Set ℝ} {h : ℝ} (hJ : IsOpen J) (hh : h ∈ J)
    (hL : AnalyticAt ℝ launch h) (hparam : ∀ s ∈ J, polynomialEnergy H (launch s) = s)
    (O : ReferenceEnergyOrbit (polynomialField P Q 0) (polynomialEnergy H) (launch h) h) :
    Nonempty (TransverseEnergyFlight (polynomialField P Q) launch (launch '' J) (polynomialEnergy H) h) := by
  let T := O.period
  let E := polynomialEnergy H
  let v := polynomialField P Q 0 (launch h)
  have hT : 0 < T := O.period_pos
  have hE := analyticAt_polynomialEnergy H (launch h)
  have hstart : O.path 0 = launch h := O.start
  have hdE : fderiv ℝ E (launch h) v = 0 := by
    have hd := hE.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (O.solves 0) hstart.symm
    have hx : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hconst : HasDerivWithinAt (E ∘ O.path) 0 (Icc 0 T) 0 :=
      (hasDerivAt_const (0 : ℝ) h).hasDerivWithinAt.congr_of_mem (fun _ ht => O.level _ ht) hx
    have hu := uniqueDiffOn_Icc hT _ hx
    simpa only [v, hstart] using (hd.hasDerivWithinAt.derivWithin hu).symm.trans (hconst.derivWithin hu)
  obtain ⟨height, hheight, hchart, hv⟩ := exists_analytic_sectionHeight hJ hh hL hE hparam O.nonsingular hdE
  obtain ⟨A, hA⟩ := exists_polynomial_analyticFlightTube hPdeg hQdeg hP hQ hT.le
    (lt_add_of_pos_right T zero_lt_one) hL O.path O.start
    (fun t _ => (O.solves t).hasDerivWithinAt)
  have hAclosed : A.flow ((0, h), T) = launch h :=
    (hA ⟨hT.le, le_add_of_nonneg_right zero_le_one⟩).trans O.closed
  have hD (t : ℝ) (ht : t ∈ Icc 0 T) (hxt : O.path t = launch h) :
      deriv (fun s => height (A.flow ((0, h), s))) t = 1 := by
    have hf : AnalyticAt ℝ (fun s => A.flow ((0, h), s)) t :=
      (A.regular t ht).fun_comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have haEq : A.flow ((0, h), t) = launch h :=
      (hA (Icc_subset_Icc_right (le_add_of_nonneg_right zero_le_one) ht)).trans hxt
    have hand : AnalyticAt ℝ (fun s => height (A.flow ((0, h), s))) t :=
      hheight.fun_comp_of_eq hf haEq
    have ht' : t ∈ Icc 0 (T + 1) := Icc_subset_Icc_right (le_add_of_nonneg_right zero_le_one) ht
    have hd := hheight.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq t (O.solves t) hxt.symm
    have hd' : HasDerivWithinAt (fun s => height (A.flow ((0, h), s))) 1 (Icc 0 (T + 1)) t := by
      have hd₁ : HasDerivAt (height ∘ O.path) 1 t := by simpa only [hxt, hv] using hd
      exact hd₁.hasDerivWithinAt.congr_of_mem (fun s hs => congrArg height (hA hs)) ht'
    have hu := uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1) t ht'
    exact (hand.differentiableAt.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans (hd'.derivWithin hu)
  refine ⟨⟨T, A, height, hT, ?_, hAclosed, hchart, hheight, hE, hparam h hh, ?_, ?_, ?_⟩⟩
  · exact Filter.Eventually.mono (hJ.mem_nhds hh) (fun s hs => mem_image_of_mem _ hs)
  · rw [hD 0 ⟨le_rfl, hT.le⟩ O.start]; exact one_ne_zero
  · rw [hD T ⟨hT.le, le_rfl⟩ O.closed]; exact one_ne_zero
  · intro t ht
    have heq' : A.flow ((0, h), t) = O.path t :=
      hA (Icc_subset_Icc_right (le_add_of_nonneg_right zero_le_one) (Ioo_subset_Icc_self ht))
    rw [heq']
    have he : polynomialEnergy H (O.path t) = h := O.level t (Ioo_subset_Icc_self ht)
    refine not_mem_closure_energySection (energy := polynomialEnergy H) ?_
      (analyticAt_polynomialEnergy H _).continuousAt hparam ?_
    · rw [he]
      exact hL.continuousAt
    · rw [he]
      exact (O.no_early_return t ht).symm

end SingleResidueQuartic
