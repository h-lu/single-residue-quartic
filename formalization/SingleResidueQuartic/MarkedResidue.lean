module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import TauCeti.Analysis.Contour.Residue.Quotient
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-! The local bridge in Definition 1.1 and §2. Transversality gives the
coordinates `(S,H)`, and the residue of the actual restricted one-form is `U/V`.
The one-variable residue and simple-pole computation are from TauCeti. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Filter
open scoped ContDiff Topology

abbrev Plane := ℂ × ℂ

/-- The partial derivative in the physical `X` coordinate. -/
def partialX (F : Plane → ℂ) (z : Plane) : ℂ :=
  fderiv ℂ F z (1, 0)

/-- The partial derivative in the physical `Y` coordinate. -/
def partialY (F : Plane → ℂ) (z : Plane) : ℂ :=
  fderiv ℂ F z (0, 1)

/-- `U`, the numerator one-form applied to the energy-fiber tangent `(H_Y,−H_X)`. -/
def tangentNumerator (P Q H : Plane → ℂ) (z : Plane) : ℂ :=
  P z * partialY H z - Q z * partialX H z

/-- `V`, the determinant of the derivative of `(S,H)` in the physical coordinates. -/
def transverseDenominator (S H : Plane → ℂ) (z : Plane) : ℂ :=
  partialX S z * partialY H z - partialY S z * partialX H z

/-- The coefficient of `dw` in the pullback of `(P dX + Q dY)/S` along `γ`. -/
def fiberPullback (P Q S : Plane → ℂ) (γ : ℂ → Plane) (w : ℂ) : ℂ :=
  (P (γ w) * (deriv γ w).1 + Q (γ w) * (deriv γ w).2) / S (γ w)

private lemma differential_coordinates (F : Plane → ℂ) (z v : Plane) :
    fderiv ℂ F z v = partialX F z * v.1 + partialY F z * v.2 := by
  have hv : v = v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane) := by
    ext <;> simp
  calc
    fderiv ℂ F z v = fderiv ℂ F z (v.1 • ((1, 0) : Plane) + v.2 • ((0, 1) : Plane)) :=
      congrArg (fderiv ℂ F z) hv
    _ = _ := by
      rw [map_add, map_smul, map_smul]
      simp only [partialX, partialY, smul_eq_mul, mul_comm]

private lemma cofactor_fst (S H : Plane → ℂ) (z v : Plane) :
    transverseDenominator S H z * v.1 =
      partialY H z * fderiv ℂ S z v - partialY S z * fderiv ℂ H z v := by
  rw [differential_coordinates S, differential_coordinates H, transverseDenominator]
  ring

private lemma cofactor_snd (S H : Plane → ℂ) (z v : Plane) :
    transverseDenominator S H z * v.2 =
      partialX S z * fderiv ℂ H z v - partialX H z * fderiv ℂ S z v := by
  rw [differential_coordinates S, differential_coordinates H, transverseDenominator]
  ring

private lemma jacobian_injective {S H : Plane → ℂ} {z : Plane}
    (hV : transverseDenominator S H z ≠ 0) :
    Function.Injective ((fderiv ℂ S z).prod (fderiv ℂ H z)) := by
  apply (injective_iff_map_eq_zero _).2
  intro v hv
  have hs : fderiv ℂ S z v = 0 := congrArg Prod.fst hv
  have hh : fderiv ℂ H z v = 0 := congrArg Prod.snd hv
  apply Prod.ext
  · exact (mul_eq_zero.mp (by simpa [hs, hh] using cofactor_fst S H z v)).resolve_left hV
  · exact (mul_eq_zero.mp (by simpa [hs, hh] using cofactor_snd S H z v)).resolve_left hV

/-- When `V ≠ 0`, `(S,H)` has a two-sided holomorphic local inverse at the mark. -/
theorem exists_analytic_marked_coordinates {S H : Plane → ℂ} {z : Plane}
    (hS : AnalyticAt ℂ S z) (hH : AnalyticAt ℂ H z) (hV : transverseDenominator S H z ≠ 0) :
    ∃ G : Plane → Plane, G (S z, H z) = z ∧ AnalyticAt ℂ G (S z, H z) ∧
      (∀ᶠ w in 𝓝 (S z, H z), (S (G w), H (G w)) = w) ∧
      (∀ᶠ q in 𝓝 z, G (S q, H q) = q) := by
  let D := (fderiv ℂ S z).prod (fderiv ℂ H z)
  let E := (LinearEquiv.ofInjectiveEndo D.toLinearMap (jacobian_injective hV)).toContinuousLinearEquiv
  have hF : ContDiffAt ℂ ω (fun q => (S q, H q)) z := (hS.prod hH).contDiffAt
  have hD : HasFDerivAt (fun q => (S q, H q)) (E : Plane →L[ℂ] Plane) z :=
    hS.differentiableAt.hasFDerivAt.prodMk hH.differentiableAt.hasFDerivAt
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  have hstrict := hF.hasStrictFDerivAt hD hω
  refine ⟨hF.localInverse hD hω, hF.localInverse_apply_image hD hω,
    (hF.to_localInverse hD hω).analyticAt, ?_, ?_⟩
  · exact hstrict.eventually_right_inverse
  · exact hstrict.eventually_left_inverse

/-- On the fiber through a transverse mark with `S z = 0`, `S` itself gives a
holomorphic parameter centered at zero. Its inverse has nonzero velocity. -/
theorem exists_fiber_parameter {S H : Plane → ℂ} {z : Plane}
    (hS : AnalyticAt ℂ S z) (hH : AnalyticAt ℂ H z) (hS0 : S z = 0)
    (hV : transverseDenominator S H z ≠ 0) :
    ∃ γ : ℂ → Plane, γ 0 = z ∧ AnalyticAt ℂ γ 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), S (γ w) = w ∧ H (γ w) = H z := by
  obtain ⟨G, hGz, hG, hright, _⟩ := exists_analytic_marked_coordinates hS hH hV
  rw [hS0] at hGz hG hright
  let γ : ℂ → Plane := fun w => G (w, H z)
  have hγz : γ 0 = z := hGz
  have hslice : AnalyticAt ℂ (fun w : ℂ => (w, H z)) 0 := analyticAt_id.prod analyticAt_const
  have hγ : AnalyticAt ℂ γ 0 := hG.comp (f := fun w => (w, H z)) (x := 0) hslice
  have hinv : ∀ᶠ w in 𝓝 (0 : ℂ), S (γ w) = w ∧ H (γ w) = H z := by
    filter_upwards [hslice.continuousAt.tendsto.eventually hright] with w hw
    exact ⟨congrArg Prod.fst hw, congrArg Prod.snd hw⟩
  have hcoord : HasDerivAt (S ∘ γ) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq (hinv.mono fun _ hw => hw.1)
  have hvel := (hS.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    hγ.differentiableAt.hasDerivAt hγz.symm).deriv
  refine ⟨γ, hγz, hγ, ?_, hinv⟩
  intro hz
  rw [hcoord.deriv, hz, map_zero] at hvel
  exact one_ne_zero hvel

/-- At a transverse mark, the denominator restricted to any regular
holomorphic fiber parameter has order one. The residue of the pulled-back
differential is `U/V`. The pole is simple if `U ≠ 0` and removable if `U = 0`. -/
theorem marked_fiber_residue {P Q S H : Plane → ℂ} {γ : ℂ → Plane} {a : ℂ}
    (hγ : AnalyticAt ℂ γ a) (hγ' : deriv γ a ≠ 0)
    (hP : AnalyticAt ℂ P (γ a)) (hQ : AnalyticAt ℂ Q (γ a))
    (hS : AnalyticAt ℂ S (γ a)) (hH : AnalyticAt ℂ H (γ a)) (hS0 : S (γ a) = 0)
    (hlevel : (H ∘ γ) =ᶠ[𝓝 a] fun _ => H (γ a)) (hV : transverseDenominator S H (γ a) ≠ 0) :
    analyticOrderAt (S ∘ γ) a = 1 ∧
      TauCeti.Contour.residue (fiberPullback P Q S γ) a =
        tangentNumerator P Q H (γ a) / transverseDenominator S H (γ a) ∧
      (tangentNumerator P Q H (γ a) ≠ 0 → meromorphicOrderAt (fiberPullback P Q S γ) a = -1) ∧
      (tangentNumerator P Q H (γ a) = 0 →
        ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ fiberPullback P Q S γ =ᶠ[𝓝[≠] a] g) := by
  let v := deriv γ a
  have hD := (hS.differentiableAt.hasFDerivAt.comp_hasDerivAt a hγ.differentiableAt.hasDerivAt).deriv
  have hHderiv : fderiv ℂ H (γ a) v = 0 := by
    rw [← (hH.differentiableAt.hasFDerivAt.comp_hasDerivAt a hγ.differentiableAt.hasDerivAt).deriv]
    exact ((hasDerivAt_const a (H (γ a))).congr_of_eventuallyEq hlevel).deriv
  have hDne : deriv (S ∘ γ) a ≠ 0 := by
    intro hzero
    apply hγ'
    apply (injective_iff_map_eq_zero _).mp (jacobian_injective hV)
    exact Prod.ext (hD.symm.trans hzero) hHderiv
  let N : ℂ → ℂ := fun w => P (γ w) * (deriv γ w).1 + Q (γ w) * (deriv γ w).2
  have hNx : AnalyticAt ℂ (fun w => (deriv γ w).1) a :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt v).comp (f := deriv γ) (x := a) hγ.deriv
  have hNy : AnalyticAt ℂ (fun w => (deriv γ w).2) a :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt v).comp (f := deriv γ) (x := a) hγ.deriv
  have hN : AnalyticAt ℂ N a := ((hP.comp hγ).mul hNx).add ((hQ.comp hγ).mul hNy)
  have hDen := hS.comp hγ
  have hcross : N a * transverseDenominator S H (γ a) =
      tangentNumerator P Q H (γ a) * deriv (S ∘ γ) a := by
    calc
      N a * transverseDenominator S H (γ a) =
          P (γ a) * (transverseDenominator S H (γ a) * v.1) +
          Q (γ a) * (transverseDenominator S H (γ a) * v.2) := by
        change (P (γ a) * v.1 + Q (γ a) * v.2) * _ = _
        ring
      _ = _ := by
        rw [cofactor_fst, cofactor_snd, hHderiv, hD, tangentNumerator]
        ring
  have hzero : N a = 0 ↔ tangentNumerator P Q H (γ a) = 0 := by
    constructor
    · intro h
      rw [h, zero_mul] at hcross
      exact (mul_eq_zero.mp hcross.symm).resolve_right hDne
    · intro h
      rw [h, zero_mul] at hcross
      exact (mul_eq_zero.mp hcross).resolve_right hV
  refine ⟨hDen.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hS0 hDne, ?_, ?_, ?_⟩
  · change TauCeti.Contour.residue (fun w => N w / (S ∘ γ) w) a = _
    rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hN hDen hS0 hDne]
    exact (div_eq_div_iff hDne hV).2 hcross
  · intro hU
    exact TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one hN (hU ∘ hzero.mp) hDen hS0 hDne
  · intro hU
    -- Cancel the common `(w - a)` off the mark, using the analytic divided differences.
    refine ⟨fun w => dslope N a w / dslope (S ∘ γ) a w, (hN.dslope a).div (hDen.dslope a) ?_, ?_⟩
    · simpa only [dslope_same] using hDne
    · filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ a)
      change N w / (S ∘ γ) w = _
      have hDen0 : (S ∘ γ) a = 0 := hS0
      simp only [dslope_of_ne _ hw, slope_def_field, hzero.mpr hU, hDen0, sub_zero]
      exact (div_div_div_cancel_right₀ (sub_ne_zero.mpr hw) _ _).symm

end SingleResidueQuartic
