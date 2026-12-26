module
public import SingleResidueQuartic.Numerals
public import SingleResidueQuartic.MarkedResidue
public import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing

/-! The transverse residue bridge in physical polynomial coordinates.
The variable indices `0,1` stand for `X,Y`; these are not sheared coordinates. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Filter MvPolynomial
open scoped Topology

abbrev PlanePolynomial := MvPolynomial (Fin 2) ℂ

def planeCoordinates : Plane →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.fst ℂ ℂ ℂ)
    (fun _ => ContinuousLinearMap.snd ℂ ℂ ℂ))

private lemma planeCoordinates_zero (z : Plane) : planeCoordinates z 0 = z.1 := by
  simp [planeCoordinates]

private lemma planeCoordinates_one (z : Plane) : planeCoordinates z 1 = z.2 := by
  change planeCoordinates z (Fin.succ (0 : Fin 1)) = z.2
  rw [planeCoordinates, ContinuousLinearMap.pi_apply, Fin.cases_succ]
  simp

def evalPlane (F : PlanePolynomial) (z : Plane) : ℂ := eval (planeCoordinates z) F

theorem analyticAt_evalPlane (F : PlanePolynomial) (z : Plane) :
    AnalyticAt ℂ (evalPlane F) z :=
  (AnalyticOnNhd.eval_continuousLinearMap planeCoordinates F) z (Set.mem_univ z)

private theorem evalPlane_derivative (F : PlanePolynomial) (z v : Plane) :
    fderiv ℂ (evalPlane F) z v =
      ∑ j, evalPlane (pderiv j F) z * planeCoordinates v j := by
  have hf := (F.hasFDerivAt_eval (planeCoordinates z)).comp z planeCoordinates.hasFDerivAt
  change fderiv ℂ (fun y : Plane => eval (planeCoordinates y) F) z v = _
  simpa [evalPlane, Function.comp_def, ContinuousLinearMap.comp_apply, sum_apply, smul_eq_mul]
    using congrArg (fun L : Plane →L[ℂ] ℂ => L v) hf.fderiv

theorem partialX_evalPlane (F : PlanePolynomial) (z : Plane) :
    partialX (evalPlane F) z = evalPlane (pderiv 0 F) z := by
  rw [partialX, evalPlane_derivative, Fin.sum_univ_two]
  rw [planeCoordinates_zero, planeCoordinates_one]
  simp

theorem partialY_evalPlane (F : PlanePolynomial) (z : Plane) :
    partialY (evalPlane F) z = evalPlane (pderiv 1 F) z := by
  rw [partialY, evalPlane_derivative, Fin.sum_univ_two]
  rw [planeCoordinates_zero, planeCoordinates_one]
  simp

/-- The polynomial `U` in §2. This uses `P,Q` before or after absorbing the constant `μ`. -/
def polynomialNumerator (P Q H : PlanePolynomial) : PlanePolynomial :=
  P * pderiv 1 H - Q * pderiv 0 H

/-- The polynomial `V` in (1.1). -/
def polynomialDenominator (S H : PlanePolynomial) : PlanePolynomial :=
  pderiv 0 S * pderiv 1 H - pderiv 1 S * pderiv 0 H

theorem eval_polynomialNumerator (P Q H : PlanePolynomial) (z : Plane) :
    evalPlane (polynomialNumerator P Q H) z =
      tangentNumerator (evalPlane P) (evalPlane Q) (evalPlane H) z := by
  rw [tangentNumerator, partialY_evalPlane, partialX_evalPlane]
  simp [polynomialNumerator, evalPlane]

theorem eval_polynomialDenominator (S H : PlanePolynomial) (z : Plane) :
    evalPlane (polynomialDenominator S H) z =
      transverseDenominator (evalPlane S) (evalPlane H) z := by
  rw [transverseDenominator, partialY_evalPlane, partialY_evalPlane,
    partialX_evalPlane, partialX_evalPlane]
  simp [polynomialDenominator, evalPlane]

/-- The marked residue at a transverse polynomial fiber, in terms of evaluations of `U,V`. -/
theorem exists_marked_polynomial_fiber_residue {P Q S H : PlanePolynomial} {z : Plane}
    (hS : evalPlane S z = 0) (hV : evalPlane (polynomialDenominator S H) z ≠ 0) :
    ∃ γ : ℂ → Plane, γ 0 = z ∧ AnalyticAt ℂ γ 0 ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), evalPlane S (γ w) = w ∧ evalPlane H (γ w) = evalPlane H z) ∧
      TauCeti.Contour.residue (fiberPullback (evalPlane P) (evalPlane Q) (evalPlane S) γ) 0 =
        evalPlane (polynomialNumerator P Q H) z / evalPlane (polynomialDenominator S H) z := by
  rw [eval_polynomialDenominator] at hV
  obtain ⟨γ, hγz, hγ, hvel, hcoords⟩ :=
    exists_fiber_parameter (analyticAt_evalPlane S z) (analyticAt_evalPlane H z) hS hV
  have hlevel : (evalPlane H ∘ γ) =ᶠ[𝓝 0] fun _ => evalPlane H (γ 0) := by
    filter_upwards [hcoords] with w hw
    simpa only [Function.comp_apply, hγz] using hw.2
  have formula := marked_fiber_residue hγ hvel (analyticAt_evalPlane P _) (analyticAt_evalPlane Q _)
    (analyticAt_evalPlane S _) (analyticAt_evalPlane H _) (hγz.symm ▸ hS) hlevel (hγz.symm ▸ hV)
  refine ⟨γ, hγz, hγ, hcoords, ?_⟩
  simpa only [hγz, eval_polynomialNumerator, eval_polynomialDenominator] using formula.2.1

/-- The degree estimates for `U,V` before taking their maximum `r` in §2. -/
theorem polynomial_residue_degree_bounds (P Q S H : PlanePolynomial) :
    (polynomialNumerator P Q H).totalDegree ≤ max P.totalDegree Q.totalDegree + (H.totalDegree - 1) ∧
    (polynomialDenominator S H).totalDegree ≤ (S.totalDegree - 1) + (H.totalDegree - 1) := by
  constructor
  · unfold polynomialNumerator
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add (le_max_left _ _) (totalDegree_pderiv_le _ _))
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add (le_max_right _ _) (totalDegree_pderiv_le _ _))
  · unfold polynomialDenominator
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_pderiv_le _ _) (totalDegree_pderiv_le _ _))

end SingleResidueQuartic
