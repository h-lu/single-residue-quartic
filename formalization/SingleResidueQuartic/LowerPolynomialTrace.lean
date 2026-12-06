module

public import SingleResidueQuartic.LowerMovingOval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Polynomial parameter dependence in the shifted trace lift

The input is a polynomial in t with coefficients in ℂ[Z]. Its outer
degree is bounded by e and each coefficient has Z-degree at most 2m.
The same linear lift is applied to every coefficient, before substituting
t = (H−1)/η. The cleared restrictions also have a bounded coefficient
sum, analytic even at η=0.

A constant affine trace at a fixed t gives exactly the same restriction
on that fiber. This permits reuse of the existing physical fiber
identities without changing the affine development.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open Polynomial
open scoped Polynomial

/-- A bivariate polynomial, with separate degree bounds in Z and t.
The outer polynomial variable is t; the coefficient polynomials use Z. -/
structure PolynomialTrace (m e : ℕ) where
  polynomial : Polynomial ℂ[X]
  parameter_degree : polynomial.natDegree ≤ e
  coefficient_degree : ∀ j, (polynomial.coeff j).natDegree ≤ 2*m

namespace PolynomialTrace

variable {m e : ℕ} (A : PolynomialTrace m e)

/-- The original input polynomial at parameter t, without truncation. -/
def input (t : ℂ) : ℂ[X] := A.polynomial.eval (C t)

theorem input_eq_sum (t : ℂ) :
    A.input t = ∑ j ∈ Finset.range (e+1), C (t^j) * A.polynomial.coeff j := by
  unfold input
  conv_lhs => rw [A.polynomial.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le A.parameter_degree)]
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [eval_mul, eval_C, eval_pow, eval_X, ← C_pow, mul_comm]

theorem input_degree (t : ℂ) : (A.input t).natDegree ≤ 2*m := by
  rw [A.input_eq_sum]
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le ..).trans (A.coefficient_degree j)

private theorem shiftedLift_zero (b m : ℕ) : shiftedLift b m 0 = 0 := by
  simp [shiftedLift]

private theorem shiftedLift_sum {ι : Type*} (b m : ℕ) (s : Finset ι) (p : ι → ℂ[X]) :
    shiftedLift b m (∑ i ∈ s, p i) = ∑ i ∈ s, shiftedLift b m (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shiftedLift_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, shiftedLift_add, ih]

/-- Linearity gives the entire coefficientwise lift with independent t.
The finite sum uses the same bandwidth for every input coefficient. -/
theorem shiftedLift_input (b : ℕ) (t : ℂ) :
    shiftedLift b m (A.input t) = ∑ j ∈ Finset.range (e+1),
      MvPolynomial.C (t^j) * shiftedLift b m (A.polynomial.coeff j) := by
  rw [A.input_eq_sum, shiftedLift_sum]
  simp only [shiftedLift_C_mul]

/-- The physical polynomial substituting (H−1)/η into the lifted sum.
This is one polynomial for a fixed η, not a choice for each oval. -/
def lifted (b : ℕ) (η : ℂ) : PlanePolynomial :=
  ∑ j ∈ Finset.range (e+1), (MvPolynomial.C η⁻¹ * (shearedEnergy b - 1))^j *
    shiftedLift b m (A.polynomial.coeff j)

/-- The exact degree cap in Proposition 3.2, for any parameter degree e. -/
theorem lifted_degree {b : ℕ} (hb : 2 ≤ b) (η : ℂ) :
    (A.lifted b η).totalDegree ≤ 3*b+m/b+2*b*e := by
  have hH : (shearedEnergy b - 1).totalDegree ≤ 2*b := by
    exact (MvPolynomial.totalDegree_sub ..).trans (by simp [shearedEnergy_degree hb])
  have hparam : (MvPolynomial.C η⁻¹ * (shearedEnergy b - 1)).totalDegree ≤ 2*b :=
    (MvPolynomial.totalDegree_mul ..).trans (by simpa only [MvPolynomial.totalDegree_C, zero_add] using hH)
  unfold lifted
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  have hje : j ≤ e := by simpa using hj
  have hpow := (MvPolynomial.totalDegree_pow _ j).trans (Nat.mul_le_mul_left j hparam)
  apply (MvPolynomial.totalDegree_mul ..).trans
  calc
    _ ≤ j*(2*b)+(3*b+m/b) :=
      Nat.add_le_add hpow (shiftedLift_degree hb m _)
    _ ≤ _ := by
      rw [Nat.add_comm, Nat.mul_comm j]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hje) _

/-- A constant affine trace, used only on a fiber with the indicated t. -/
def atParameter (t : ℂ) : AffineTrace m :=
  ⟨A.input t, 0, A.input_degree t, by simp⟩

@[simp] theorem atParameter_input (t u : ℂ) : (A.atParameter t).input u = A.input t := by
  simp [atParameter, AffineTrace.input]

@[simp] theorem atParameter_lifted (b : ℕ) (η t : ℂ) :
    (A.atParameter t).lifted b η = shiftedLift b m (A.input t) := by
  simp [atParameter, AffineTrace.lifted, liftedAffine, affineEnergySubstitution, shiftedLift_zero]

@[simp] theorem atParameter_cleared (b : ℕ) (r t u : ℂ) :
    (A.atParameter t).cleared b (r,u) = clearedRestriction b m r (shiftedLift b m (A.input t)) := by
  simp [atParameter, AffineTrace.cleared, clearedAffine, shiftedLift_zero, clearedRestriction]

/-- The extended cleared restriction, with independent radius and t.
It is exactly the cleared restriction of the constant trace at t. -/
def cleared (b : ℕ) (q : ℂ × ℂ) : ℂ[X] := (A.atParameter q.2).cleared b q

theorem cleared_degree {b : ℕ} (hb : 2 ≤ b) (q : ℂ × ℂ) :
    (A.cleared b q).natDegree ≤ 2*m :=
  clearedAffine_degree hb m _ _ q

theorem cleared_one {b : ℕ} (hb : 2 ≤ b) (t : ℂ) :
    A.cleared b (1,t) = A.input t := by
  rw [cleared, AffineTrace.cleared_one hb, atParameter_input]

/-- The cleared restriction is also the bounded sum of the individually
cleared coefficients. Equality is of polynomials, including at Z=0. -/
theorem cleared_eq_sum {b : ℕ} (hb : 2 ≤ b) (r t : ℂ) :
    A.cleared b (r,t) = ∑ j ∈ Finset.range (e+1),
      C (t^j) * clearedRestriction b m r (shiftedLift b m (A.polynomial.coeff j)) := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono
  intro z hz
  have hn : z ≠ 0 := by simpa using hz
  change (A.cleared b (r,t)).eval z = _
  rw [cleared, atParameter_cleared, eval_clearedRestriction r (shiftedLift_flatDegree hb m _) hn,
    A.shiftedLift_input, eval_finsetSum]
  simp only [evalPlane, map_sum, map_mul, MvPolynomial.eval_C, eval_mul, eval_C]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_clearedRestriction r (shiftedLift_flatDegree hb m _) hn]
  unfold evalPlane
  ring

/-- The entire energy-substituted polynomial agrees with the frozen
lift when evaluated on the moving fiber. η is used only off zero. -/
theorem eval_lifted {b : ℕ} {r t η z : ℂ} (he : η ≠ 0)
    (hr : r^2 = 1+η*t) (hz : z ≠ 0) :
    evalPlane (A.lifted b η) (fiberPoint b r z) =
      evalPlane ((A.atParameter t).lifted b η) (fiberPoint b r z) := by
  have hparam : evalPlane (MvPolynomial.C η⁻¹ * (shearedEnergy b - 1)) (fiberPoint b r z) = t := by
    change MvPolynomial.eval (planeCoordinates (fiberPoint b r z)) (_ * _) = _
    rw [map_mul, MvPolynomial.eval_C, map_sub, map_one]
    change η⁻¹*(evalPlane (shearedEnergy b) (fiberPoint b r z)-1) = t
    rw [(fiberPoint_coordinates b r hz).1, hr, add_sub_cancel_left]
    field_simp
  rw [A.atParameter_lifted, A.shiftedLift_input, lifted]
  simp only [evalPlane, map_sum, map_mul, map_pow, MvPolynomial.eval_C]
  apply Finset.sum_congr rfl
  intro j _
  simp only [evalPlane, map_mul, MvPolynomial.eval_C] at hparam
  rw [hparam]

/-- Exact clearing of the actual physical polynomial on the punctured fiber. -/
theorem eval_cleared {b : ℕ} (hb : 2 ≤ b) {r t η z : ℂ} (he : η ≠ 0)
    (hr : r^2=1+η*t) (hz : z ≠ 0) :
    (A.cleared b (r,t)).eval z = z^m * evalPlane (A.lifted b η) (fiberPoint b r z) := by
  rw [cleared, atParameter_cleared, eval_clearedRestriction r (shiftedLift_flatDegree hb m _) hz,
    A.eval_lifted he hr hz, atParameter_lifted]

/-- Joint polynomial analyticity of a single cleared coefficient, obtained
by taking the constant slice of the existing affine evaluation theorem. -/
private theorem analyticAt_coefficient (b m : ℕ) (p : ℂ[X]) (q : ℂ × ℂ) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => (clearedRestriction b m v.1 (shiftedLift b m p)).eval v.2) q := by
  have hproj : AnalyticAt ℂ (fun v : ℂ × ℂ => ((v.1,(0:ℂ)),v.2)) q :=
    (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
  have h := (analyticAt_eval_clearedAffine b m p 0 ((q.1,0),q.2)).comp
    (f := fun v : ℂ × ℂ => ((v.1,(0:ℂ)),v.2)) hproj
  simpa [clearedAffine, Function.comp_def] using h

/-- Joint analyticity of the whole cleared evaluation, before restricting
to the real moving radius. It holds for all independent complex r,t,Z. -/
theorem analyticAt_eval_cleared {b : ℕ} (hb : 2 ≤ b) (q : (ℂ × ℂ) × ℂ) :
    AnalyticAt ℂ (fun v : (ℂ × ℂ) × ℂ => (A.cleared b v.1).eval v.2) q := by
  have hproj : AnalyticAt ℂ (fun v : (ℂ × ℂ) × ℂ => (v.1.1,v.2)) q :=
    (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
  have hj (j : ℕ) :
      AnalyticAt ℂ (fun v : (ℂ × ℂ) × ℂ => v.1.2^j *
        (clearedRestriction b m v.1.1 (shiftedLift b m (A.polynomial.coeff j))).eval v.2) q :=
    ((analyticAt_snd.comp analyticAt_fst).pow j).mul
      ((analyticAt_coefficient b m _ _).comp hproj)
  convert Finset.analyticAt_sum (Finset.range (e+1)) (fun j _ => hj j) using 1
  funext v
  rcases v with ⟨⟨r,t⟩,z⟩
  rw [A.cleared_eq_sum hb, eval_finsetSum, Finset.sum_apply]
  simp only [eval_mul, eval_C]

end PolynomialTrace

end SingleResidueQuartic.Lower
