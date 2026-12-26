module

public import SingleResidueQuartic.LowerTraceLift
public import SingleResidueQuartic.LowerPencil
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual restrictions to the moving complex fibers

Use the normalized coordinate ζ with Z=rζ and h=r². Clearing by ζ^m
uses precisely the flat degree cap, so it introduces no extra factor at
the origin on the reference circle.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open Filter Set
open scoped Topology Polynomial

/-- The flat coordinates on the fiber of energy r², normalized by Z=rζ. -/
def flatX (r z : ℂ) : ℂ := r*(z+z⁻¹)/2
def flatV (r z : ℂ) : ℂ := r*(z-z⁻¹)/(2*Complex.I)

/-- The complex fiber parametrization, in the physical variables. -/
def fiberPoint (b : ℕ) (r z : ℂ) : Plane :=
  (flatX r z, flatX r z ^ b + flatV r z)

theorem flat_coordinates (r : ℂ) {z : ℂ} (hz : z ≠ 0) :
    flatX r z ^ 2 + flatV r z ^ 2 = r^2 ∧
      flatX r z + Complex.I * flatV r z = r*z := by
  constructor
  · unfold flatX flatV
    field_simp
    linear_combination (r*z^2-r)^2 * Complex.I_sq
  · unfold flatX flatV
    field_simp
    ring

@[simp] theorem eval_shear (b : ℕ) (x y : ℂ) :
    evalPlane (shear b) (x,y) = y-x^b := by
  unfold evalPlane shear
  rw [map_sub, map_pow]
  exact congrArg₂ (· - ·) (evalPlane_Y x y) (congrArg (· ^ b) (evalPlane_X x y))

@[simp] theorem eval_energy (b : ℕ) (x y : ℂ) :
    evalPlane (shearedEnergy b) (x,y) = x^2+(y-x^b)^2 := by
  unfold shearedEnergy
  change MvPolynomial.eval (planeCoordinates (x,y)) (_+_) = _
  rw [map_add, map_pow, map_pow]
  change evalPlane (MvPolynomial.X 0) (x,y)^2 + evalPlane (shear b) (x,y)^2 = _
  rw [evalPlane_X, eval_shear]

@[simp] theorem eval_coordinate (b : ℕ) (x y : ℂ) :
    evalPlane (shearedCoordinate b) (x,y) = x+Complex.I*(y-x^b) := by
  unfold shearedCoordinate
  change MvPolynomial.eval (planeCoordinates (x,y)) (_+_) = _
  rw [map_add, map_mul, MvPolynomial.eval_C]
  change evalPlane (MvPolynomial.X 0) (x,y) + Complex.I*evalPlane (shear b) (x,y) = _
  rw [evalPlane_X, eval_shear]

theorem fiberPoint_coordinates (b : ℕ) (r : ℂ) {z : ℂ} (hz : z ≠ 0) :
    evalPlane (shearedEnergy b) (fiberPoint b r z) = r^2 ∧
      evalPlane (shearedCoordinate b) (fiberPoint b r z) = r*z := by
  simpa [fiberPoint] using flat_coordinates r hz

open Polynomial

/-- The two fixed quadratic numerators of the flat coordinates at r=1. -/
def xNumerator : ℂ[X] := C (1/2) * (X^2+1)
def vNumerator : ℂ[X] := C (1/(2*Complex.I)) * (X^2-1)

/-- ζ^m times a flat monomial, at unit radius. The nonnegative exponent
m−i−j is justified for every monomial in the support below. -/
def clearedMonomial (m : ℕ) (d : Fin 2 →₀ ℕ) : ℂ[X] :=
  X^(m-(d 0+d 1)) * xNumerator^(d 0) * vNumerator^(d 1)

/-- The actual cleared restriction of a physical polynomial to a moving
fiber, built coefficientwise after the shear. Radius dependence is a
polynomial in r. The input flat-degree cap makes the restriction exact. -/
def clearedRestriction (b m : ℕ) (r : ℂ) (L : PlanePolynomial) : ℂ[X] :=
  ∑ d ∈ (flatten b L).support,
    C ((flatten b L).coeff d * r^(d 0+d 1)) * clearedMonomial m d

private theorem xNumerator_degree : xNumerator.natDegree ≤ 2 :=
  (natDegree_C_mul_le ..).trans ((natDegree_add_le ..).trans (by simp))

private theorem vNumerator_degree : vNumerator.natDegree ≤ 2 :=
  (natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans (by simp))

private theorem monomial_weight_le {F : PlanePolynomial} {d : Fin 2 →₀ ℕ}
    (hd : d ∈ F.support) : d 0+d 1 ≤ F.totalDegree := by
  have h := MvPolynomial.le_totalDegree hd
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h

theorem clearedRestriction_degree {b m : ℕ} (r : ℂ) {L : PlanePolynomial}
    (hL : (flatten b L).totalDegree ≤ m) :
    (clearedRestriction b m r L).natDegree ≤ 2*m := by
  unfold clearedRestriction
  apply natDegree_sum_le_of_forall_le
  intro d hd
  have hw := (monomial_weight_le hd).trans hL
  have hx := natDegree_pow_le (p := xNumerator) (n := d 0)
  have hv := natDegree_pow_le (p := vNumerator) (n := d 1)
  have h1 : (xNumerator^(d 0)).natDegree ≤ d 0*2 :=
    hx.trans (Nat.mul_le_mul_left _ xNumerator_degree)
  have h2 : (vNumerator^(d 1)).natDegree ≤ d 1*2 :=
    hv.trans (Nat.mul_le_mul_left _ vNumerator_degree)
  apply (natDegree_C_mul_le ..).trans
  unfold clearedMonomial
  exact (natDegree_mul_le_of_le
    (natDegree_mul_le_of_le (natDegree_X_pow_le _) h1) h2).trans (by omega)

private theorem flatX_mul (r : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z*flatX r z = r*xNumerator.eval z := by
  simp [flatX, xNumerator]
  field_simp

private theorem flatV_mul (r : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z*flatV r z = r*vNumerator.eval z := by
  simp [flatV, vNumerator]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem eval_clearedRestriction {b m : ℕ} (r : ℂ) {L : PlanePolynomial}
    (hL : (flatten b L).totalDegree ≤ m) {z : ℂ} (hz : z ≠ 0) :
    (clearedRestriction b m r L).eval z = z^m * evalPlane L (fiberPoint b r z) := by
  rw [fiberPoint, ← eval_flatten]
  unfold clearedRestriction
  rw [eval_finsetSum]
  let F := flatten b L
  change _ = z^m * evalPlane F (flatX r z, flatV r z)
  conv_rhs => rw [F.as_sum]
  change _ = z^m * MvPolynomial.eval (planeCoordinates (flatX r z,flatV r z)) _
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hw := (monomial_weight_le hd).trans hL
  simp only [eval_mul, eval_C, eval_pow, eval_X, clearedMonomial, MvPolynomial.eval_monomial,
    Finsupp.prod_pow, Fin.prod_univ_two]
  have hx : planeCoordinates (flatX r z,flatV r z) 0 = flatX r z := by
    simpa [evalPlane] using evalPlane_X (flatX r z) (flatV r z)
  have hv : planeCoordinates (flatX r z,flatV r z) 1 = flatV r z := by
    simpa [evalPlane] using evalPlane_Y (flatX r z) (flatV r z)
  rw [hx, hv, pow_add]
  calc
    _ = F.coeff d*z^(m-(d 0+d 1))*(r*xNumerator.eval z)^d 0*(r*vNumerator.eval z)^d 1 := by
      simp only [mul_pow]
      ring
    _ = _ := by
      rw [← flatX_mul r hz, ← flatV_mul r hz, mul_pow, mul_pow]
      have he : m-(d 0+d 1)+d 0+d 1=m := by omega
      calc
        _ = z^(m-(d 0+d 1)+d 0+d 1) * (F.coeff d * (flatX r z^d 0*flatV r z^d 1)) := by
          simp only [pow_add]
          ring
        _ = _ := by rw [he]

/-- At r=1 the cleared, shifted lift recovers the whole original polynomial,
including its value at the center, not just its values on the contour. -/
theorem clearedRestriction_shiftedLift_one {b m : ℕ} (hb : 2 ≤ b) {p : ℂ[X]}
    (hp : p.natDegree ≤ 2*m) :
    clearedRestriction b m 1 (shiftedLift b m p) = p := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono
  intro z hz
  have hn : z ≠ 0 := by simpa using hz
  change (clearedRestriction b m 1 (shiftedLift b m p)).eval z = p.eval z
  rw [eval_clearedRestriction 1 (shiftedLift_flatDegree hb m p) hn]
  obtain ⟨he,hzcoord⟩ := flat_coordinates 1 hn
  have hv : flatX 1 z ^ b + flatV 1 z - flatX 1 z ^ b = flatV 1 z := by ring
  have he' : flatX 1 z ^ 2 + (flatX 1 z ^ b + flatV 1 z - flatX 1 z ^ b)^2 = 1 := by
    simpa only [hv, one_pow] using he
  have h := eval_shiftedLift hb hp he'
  simpa only [fiberPoint, hv, hzcoord, one_mul] using h

/-- An affine input after the fixed shift and coefficientwise lift. -/
def liftedAffine (b m : ℕ) (η : ℂ) (p₀ p₁ : ℂ[X]) : PlanePolynomial :=
  affineEnergySubstitution b η (shiftedLift b m p₀) (shiftedLift b m p₁)

/-- The jointly polynomial family of clearedRestrictions, with the
auxiliary parameter t independent of r. At r²=1+η t this is the
restriction of the energy-substituted physical polynomial. -/
def clearedAffine (b m : ℕ) (p₀ p₁ : ℂ[X]) (q : ℂ × ℂ) : ℂ[X] :=
  clearedRestriction b m q.1 (shiftedLift b m p₀) +
    C q.2 * clearedRestriction b m q.1 (shiftedLift b m p₁)

theorem liftedAffine_degree {b : ℕ} (hb : 2 ≤ b) (m : ℕ) (η : ℂ) (p₀ p₁ : ℂ[X]) :
    (liftedAffine b m η p₀ p₁).totalDegree ≤ 3*b+m/b+2*b :=
  affineEnergySubstitution_degree hb η (shiftedLift_degree hb m p₀) (shiftedLift_degree hb m p₁)

theorem clearedAffine_degree {b : ℕ} (hb : 2 ≤ b) (m : ℕ) (p₀ p₁ : ℂ[X]) (q : ℂ × ℂ) :
    (clearedAffine b m p₀ p₁ q).natDegree ≤ 2*m :=
  natDegree_add_le_of_degree_le
    (clearedRestriction_degree q.1 (shiftedLift_flatDegree hb m p₀))
    ((natDegree_C_mul_le ..).trans (clearedRestriction_degree q.1 (shiftedLift_flatDegree hb m p₁)))

theorem clearedAffine_one {b m : ℕ} (hb : 2 ≤ b) {p₀ p₁ : ℂ[X]}
    (h₀ : p₀.natDegree ≤ 2*m) (h₁ : p₁.natDegree ≤ 2*m) (t : ℂ) :
    clearedAffine b m p₀ p₁ (1,t) = p₀+C t*p₁ := by
  unfold clearedAffine
  rw [clearedRestriction_shiftedLift_one hb h₀, clearedRestriction_shiftedLift_one hb h₁]

theorem eval_clearedAffine {b m : ℕ} (hb : 2 ≤ b) (p₀ p₁ : ℂ[X])
    {r t η z : ℂ} (he : η ≠ 0) (hr : r^2=1+η*t) (hz : z ≠ 0) :
    (clearedAffine b m p₀ p₁ (r,t)).eval z = z^m * evalPlane (liftedAffine b m η p₀ p₁) (fiberPoint b r z) := by
  unfold clearedAffine
  rw [eval_add, eval_mul, eval_C, eval_clearedRestriction r (shiftedLift_flatDegree hb m p₀) hz,
    eval_clearedRestriction r (shiftedLift_flatDegree hb m p₁) hz]
  change _ = z^m * MvPolynomial.eval (planeCoordinates (fiberPoint b r z)) (liftedAffine b m η p₀ p₁)
  rw [liftedAffine, affineEnergySubstitution, map_add, map_mul, map_mul, map_sub,
    MvPolynomial.eval_C, map_one]
  change _ = z^m * (evalPlane (shiftedLift b m p₀) (fiberPoint b r z) +
    η⁻¹*(evalPlane (shearedEnergy b) (fiberPoint b r z)-1)*evalPlane (shiftedLift b m p₁) (fiberPoint b r z))
  rw [(fiberPoint_coordinates b r hz).1, hr]
  field_simp
  ring

private theorem analyticAt_eval_clearedRestriction (b m : ℕ) (L : PlanePolynomial)
    (q : ℂ × ℂ) : AnalyticAt ℂ (fun p : ℂ × ℂ => (clearedRestriction b m p.1 L).eval p.2) q := by
  simp only [clearedRestriction, eval_finsetSum, eval_mul, eval_C]
  have hf (d : Fin 2 →₀ ℕ) :
      AnalyticAt ℂ (fun p : ℂ × ℂ => (flatten b L).coeff d * p.1^(d 0+d 1) *
        (clearedMonomial m d).eval p.2) q :=
    (analyticAt_const.mul (analyticAt_fst.pow _)).mul
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (clearedMonomial m d) _ (Set.mem_univ _)).comp analyticAt_snd)
  convert Finset.analyticAt_sum (flatten b L).support (fun d _ => hf d) using 1
  funext p
  rw [Finset.sum_apply]

theorem analyticAt_eval_clearedAffine (b m : ℕ) (p₀ p₁ : ℂ[X]) (q : (ℂ × ℂ) × ℂ) :
    AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => (clearedAffine b m p₀ p₁ p.1).eval p.2) q := by
  simp only [clearedAffine, eval_add, eval_mul, eval_C]
  have hproj : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => (p.1.1,p.2)) q :=
    (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
  exact ((analyticAt_eval_clearedRestriction b m _ _).comp hproj).add
    ((analyticAt_snd.comp analyticAt_fst).mul ((analyticAt_eval_clearedRestriction b m _ _).comp hproj))

end SingleResidueQuartic.Lower
