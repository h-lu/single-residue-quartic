module

public import SingleResidueQuartic.AnalyticFlight
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.FinCases

/-! A bounded-degree planar polynomial field with analytic coefficients acts
analytically on continuous paths. This supplies the ODE input to the
analytic first-return theorem without assuming an analytic flow. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Set MvPolynomial ContinuousMap
open scoped Topology ContDiff

abbrev RealPlanePolynomial := MvPolynomial (Fin 2) ℝ

def evalRealPlane (P : RealPlanePolynomial) (x : ℝ × ℝ) : ℝ :=
  eval ![x.1, x.2] P

def polynomialField (P Q : ℝ → RealPlanePolynomial) (e : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (evalRealPlane (P e) x, evalRealPlane (Q e) x)

private def possibleMonomials (D : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  ((Finset.range (D + 1)).product (Finset.range (D + 1))).image
    (fun ij => Finsupp.equivFunOnFinite.symm ![ij.1, ij.2])

private theorem support_subset_possibleMonomials {P : RealPlanePolynomial} {D : ℕ}
    (hP : P.totalDegree ≤ D) : P.support ⊆ possibleMonomials D := by
  intro m hm
  have h := (le_totalDegree hm).trans hP
  rw [Finsupp.sum_fintype m (fun (_ : Fin 2) n => n) (fun _ => rfl), Fin.sum_univ_two] at h
  rw [possibleMonomials, Finset.mem_image]
  refine ⟨(m 0, m 1), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · apply Finsupp.ext
    intro i
    rw [Finsupp.coe_equivFunOnFinite_symm]
    fin_cases i <;> rfl

private theorem evalRealPlane_eq_sum {P : RealPlanePolynomial} {D : ℕ} (hP : P.totalDegree ≤ D)
    (x : ℝ × ℝ) : evalRealPlane P x = ∑ m ∈ possibleMonomials D,
      P.coeff m * x.1 ^ m 0 * x.2 ^ m 1 := by
  calc
    _ = ∑ m ∈ P.support, P.coeff m * x.1 ^ m 0 * x.2 ^ m 1 := by
      unfold evalRealPlane
      conv_lhs => rw [P.as_sum, map_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp [mul_assoc]
    _ = _ := Finset.sum_subset (support_subset_possibleMonomials hP) (fun m _ hm => by
      simp only [mem_support_iff, not_not] at hm
      simp [hm])

theorem analyticAt_evalRealPlane (P : RealPlanePolynomial) (x : ℝ × ℝ) :
    AnalyticAt ℝ (evalRealPlane P) x := by
  have heq : evalRealPlane P = fun y => ∑ m ∈ possibleMonomials P.totalDegree,
      P.coeff m * y.1 ^ m 0 * y.2 ^ m 1 := funext (evalRealPlane_eq_sum le_rfl)
  rw [heq]
  refine Finset.analyticAt_fun_sum _ fun m _ => ?_
  exact (analyticAt_const.fun_mul (analyticAt_fst.pow (m 0))).fun_mul (analyticAt_snd.pow (m 1))

theorem polynomialField_contDiff (P Q : ℝ → RealPlanePolynomial) (e : ℝ) :
    ContDiff ℝ 1 (polynomialField P Q e) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have ha : ContDiffAt ℝ ω (polynomialField P Q e) x :=
    ((analyticAt_evalRealPlane (P e) x).prod (analyticAt_evalRealPlane (Q e) x)).contDiffAt
  exact ha.of_le le_top

private def firstCoordinatePath : UnitPath (ℝ × ℝ) →L[ℝ] UnitPath ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).compLeftContinuous ℝ _

private def secondCoordinatePath : UnitPath (ℝ × ℝ) →L[ℝ] UnitPath ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).compLeftContinuous ℝ _

private def joinPaths : UnitPath ℝ × UnitPath ℝ →L[ℝ] UnitPath (ℝ × ℝ) :=
  ((ContinuousLinearMap.inl ℝ ℝ ℝ).compLeftContinuous ℝ _).coprod
    ((ContinuousLinearMap.inr ℝ ℝ ℝ).compLeftContinuous ℝ _)

private theorem joinPaths_apply (p : UnitPath ℝ × UnitPath ℝ) (t : Icc (0 : ℝ) 1) :
    joinPaths p t = (p.1 t, p.2 t) := by
  obtain ⟨a, b⟩ := p
  change (a t, 0) + (0, b t) = _
  simp

private def polynomialLift (D : ℕ) (P : ℝ → RealPlanePolynomial)
    (p : ℝ × UnitPath (ℝ × ℝ)) : UnitPath ℝ :=
  ∑ m ∈ possibleMonomials D,
    (P p.1).coeff m • ((firstCoordinatePath p.2) ^ m 0 * (secondCoordinatePath p.2) ^ m 1)

private theorem polynomialLift_eval {D : ℕ} {P : ℝ → RealPlanePolynomial}
    (hP : ∀ e, (P e).totalDegree ≤ D) (p : ℝ × UnitPath (ℝ × ℝ)) (t : Icc (0 : ℝ) 1) :
    polynomialLift D P p t = evalRealPlane (P p.1) (p.2 t) := by
  rw [evalRealPlane_eq_sum (hP p.1)]
  let ev : UnitPath ℝ →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  change ev (polynomialLift D P p) = _
  rw [polynomialLift, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  change ((P p.1).coeff m • ((firstCoordinatePath p.2) ^ m 0 * (secondCoordinatePath p.2) ^ m 1)) t = _
  simp only [ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply, smul_eq_mul,
    mul_assoc]
  rfl

private theorem analyticAt_polynomialLift {D : ℕ} {P : ℝ → RealPlanePolynomial}
    (hP : ∀ m, AnalyticAt ℝ (fun e => (P e).coeff m) 0) (w : UnitPath (ℝ × ℝ)) :
    AnalyticAt ℝ (polynomialLift D P) (0, w) := by
  unfold polynomialLift
  refine Finset.analyticAt_fun_sum _ fun m _ => ?_
  have hcoef : AnalyticAt ℝ (fun p : ℝ × UnitPath (ℝ × ℝ) => (P p.1).coeff m) (0, w) :=
    (hP m).fun_comp_of_eq analyticAt_fst rfl
  have hx : AnalyticAt ℝ (fun p : ℝ × UnitPath (ℝ × ℝ) => firstCoordinatePath p.2) (0, w) :=
    (firstCoordinatePath.analyticAt _).fun_comp_of_eq analyticAt_snd rfl
  have hy : AnalyticAt ℝ (fun p : ℝ × UnitPath (ℝ × ℝ) => secondCoordinatePath p.2) (0, w) :=
    (secondCoordinatePath.analyticAt _).fun_comp_of_eq analyticAt_snd rfl
  exact hcoef.fun_smul ((hx.pow _).fun_mul (hy.pow _))

/-- From a real-analytic family of planar polynomial fields of degree at most
`D`, an analytic launch and a reference segment, construct the actual analytic
flight tube used by the transverse first-return theorem. -/
theorem exists_polynomial_analyticFlightTube {D : ℕ} {P Q : ℝ → RealPlanePolynomial}
    (hPdeg : ∀ e, (P e).totalDegree ≤ D) (hQdeg : ∀ e, (Q e).totalDegree ≤ D)
    (hP : ∀ m, AnalyticAt ℝ (fun e => (P e).coeff m) 0)
    (hQ : ∀ m, AnalyticAt ℝ (fun e => (Q e).coeff m) 0)
    {launch : ℝ → ℝ × ℝ} {h T B : ℝ} (hT : 0 ≤ T) (hTB : T < B)
    (hlaunch : AnalyticAt ℝ launch h) (γ : ℝ → ℝ × ℝ) (hγ0 : γ 0 = launch h)
    (hγ : IsIntegralCurveOn γ (fun _ => polynomialField P Q 0) (Icc 0 B)) :
    ∃ A : AnalyticFlightTube (polynomialField P Q) launch (0, h) T,
      EqOn (fun t => A.flow ((0, h), t)) γ (Icc 0 B) := by
  let G (p : ℝ × UnitPath (ℝ × ℝ)) := joinPaths (polynomialLift D P p, polynomialLift D Q p)
  have hG (p : ℝ × UnitPath (ℝ × ℝ)) (t : Icc (0 : ℝ) 1) :
      G p t = polynomialField P Q p.1 (p.2 t) := by
    simp only [G, joinPaths_apply, polynomialLift_eval hPdeg, polynomialLift_eval hQdeg, polynomialField]
  have hGa (w : UnitPath (ℝ × ℝ)) : AnalyticAt ℝ G (0, w) :=
    (joinPaths.analyticAt _).fun_comp_of_eq
      ((analyticAt_polynomialLift hP w).prod (analyticAt_polynomialLift hQ w)) rfl
  exact exists_analyticFlightTube_of_pathLift hT hTB (polynomialField_contDiff P Q) hlaunch
    G hG hGa γ hγ0 hγ

end SingleResidueQuartic
