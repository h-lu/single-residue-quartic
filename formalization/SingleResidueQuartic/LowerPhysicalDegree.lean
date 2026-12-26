module

public import SingleResidueQuartic.PairedMarking
public import Mathlib.Analysis.Real.Sqrt
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Ring

/-!
# Physical degree accounting for §§3 and 5

All degrees here are in the original `X,Y` variables. This module does not
assert existence of the trace lifts or any of the moving-oval conditions.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace SingleResidueQuartic.Lower

/-- The shear `v = Y - X^b`. -/
def shear (b : ℕ) : PlanePolynomial := X 1 - X 0 ^ b

/-- The paper's Hamiltonian `H = X² + (Y - X^b)²`. -/
def shearedEnergy (b : ℕ) : PlanePolynomial := X 0 ^ 2 + shear b ^ 2

/-- The paper's circle coordinate `Z = X + i(Y - X^b)`. -/
def shearedCoordinate (b : ℕ) : PlanePolynomial := X 0 + C Complex.I * shear b

/-- The positive-ray section in the physical plane, `Y = X^b, X > 0`. -/
def sectionLaunch (b : ℕ) (h : ℝ) : Plane :=
  ((Real.sqrt h : ℂ), ((Real.sqrt h : ℂ) ^ b))

private theorem eval_section_X (b : ℕ) (h : ℝ) :
    evalPlane (X 0) (sectionLaunch b h) = (Real.sqrt h : ℂ) := by
  simp [evalPlane, planeCoordinates, sectionLaunch]

private theorem eval_section_Y (b : ℕ) (h : ℝ) :
    evalPlane (X 1) (sectionLaunch b h) = (Real.sqrt h : ℂ)^b := by
  unfold evalPlane
  rw [eval_X]
  change planeCoordinates (sectionLaunch b h) (Fin.succ (0 : Fin 1)) = _
  rw [planeCoordinates, ContinuousLinearMap.pi_apply, Fin.cases_succ]
  rfl

theorem sectionLaunch_coordinates (b : ℕ) {h : ℝ} (hh : 0 < h) :
    evalPlane (shearedEnergy b) (sectionLaunch b h) = (h : ℂ) ∧
      evalPlane (shearedCoordinate b) (sectionLaunch b h) = (Real.sqrt h : ℂ) ∧
        0 < (sectionLaunch b h).1.re := by
  have hx := eval_section_X b h
  have hy := eval_section_Y b h
  change eval (planeCoordinates (sectionLaunch b h)) (X 0) = _ at hx
  change eval (planeCoordinates (sectionLaunch b h)) (X 1) = _ at hy
  simp only [evalPlane, shearedEnergy, shearedCoordinate, shear, map_add, map_mul, map_pow, map_sub,
    eval_C, hx, hy, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_zero]
  rw [← Complex.ofReal_pow, Real.sq_sqrt hh.le]
  exact ⟨rfl, trivial, by simpa [sectionLaunch] using Real.sqrt_pos.2 hh⟩

theorem shear_degree {b : ℕ} (hb : 2 ≤ b) : (shear b).totalDegree = b := by
  unfold shear
  rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt]
  · simp [totalDegree_X_pow]
  · simpa only [totalDegree_neg, totalDegree_X, totalDegree_X_pow] using (show 1 < b by omega)

theorem shearedEnergy_degree {b : ℕ} (hb : 2 ≤ b) : (shearedEnergy b).totalDegree = 2 * b := by
  have hv : shear b ≠ 0 := by
    intro h
    have hh := shear_degree hb
    simp [h] at hh
    omega
  have hsq : (shear b ^ 2).totalDegree = 2 * b := by
    rw [pow_two, totalDegree_mul_of_isDomain hv hv, shear_degree hb]
    omega
  unfold shearedEnergy
  rw [totalDegree_add_eq_right_of_totalDegree_lt, hsq]
  rw [totalDegree_X_pow, hsq]
  omega

private theorem totalDegree_C_mul_le (c : ℂ) (p : PlanePolynomial) : (C c * p).totalDegree ≤ p.totalDegree :=
  (totalDegree_mul _ _).trans_eq (by rw [totalDegree_C, zero_add])

theorem shearedCoordinate_degree_le {b : ℕ} (hb : 2 ≤ b) : (shearedCoordinate b).totalDegree ≤ b := by
  unfold shearedCoordinate
  exact (totalDegree_add _ _).trans (max_le (by rw [totalDegree_X]; omega)
    ((totalDegree_C_mul_le _ _).trans_eq (shear_degree hb)))

/-- Substitute `t=(H-1)/η` into a trace that has already been lifted coefficientwise
as `L₀ + t L₁`. This is only the parameter-substitution part of §3. -/
def affineEnergySubstitution (b : ℕ) (η : ℂ) (L₀ L₁ : PlanePolynomial) : PlanePolynomial :=
  L₀ + C η⁻¹ * (shearedEnergy b - 1) * L₁

theorem affineEnergySubstitution_degree {b d : ℕ} (hb : 2 ≤ b) (η : ℂ)
    {L₀ L₁ : PlanePolynomial} (h₀ : L₀.totalDegree ≤ d) (h₁ : L₁.totalDegree ≤ d) :
    (affineEnergySubstitution b η L₀ L₁).totalDegree ≤ d + 2 * b := by
  have hd : (shearedEnergy b - 1).totalDegree ≤ 2 * b := by
    rw [← C_1]
    exact (totalDegree_sub_C_le _ _).trans_eq (shearedEnergy_degree hb)
  unfold affineEnergySubstitution
  apply (totalDegree_add _ _).trans (max_le (h₀.trans (by omega)) ?_)
  exact (totalDegree_mul _ _).trans (by
    have h := (totalDegree_C_mul_le (η⁻¹) _).trans hd
    omega)

/-- The formal imaginary part of the coefficients of a polynomial one-form. -/
def imaginaryPolynomial (F : PlanePolynomial) : PlanePolynomial :=
  C (1 / (2 * Complex.I)) * (F - conjugatePolynomial F)

theorem imaginaryPolynomial_degree_le (F : PlanePolynomial) :
    (imaginaryPolynomial F).totalDegree ≤ F.totalDegree := by
  apply (totalDegree_C_mul_le _ _).trans ((totalDegree_sub _ _).trans_eq _)
  rw [conjugatePolynomial_totalDegree, max_self]

/-- The coefficient of `dX_i` in `T dZ`. -/
def differentialCoefficient (b : ℕ) (T : PlanePolynomial) (i : Fin 2) : PlanePolynomial :=
  T * pderiv i (shearedCoordinate b)

/-- The two physical coefficients displayed in §5. -/
theorem differentialCoefficient_formula (b : ℕ) (T : PlanePolynomial) :
    differentialCoefficient b T 0 = T * (1 - C (Complex.I * (b : ℂ)) * X 0^(b - 1)) ∧
      differentialCoefficient b T 1 = C Complex.I * T := by
  simp [differentialCoefficient, shearedCoordinate, shear, pderiv_X]
  ring_nf
  simp

/-- The coefficient of `dX_i` in `S S# dH`. -/
def baseCoefficient (b : ℕ) (S : PlanePolynomial) (i : Fin 2) : PlanePolynomial :=
  S * conjugatePolynomial S * pderiv i (shearedEnergy b)

/-- The coefficient of `dX_i` in `Im(μ T S# dZ)`. -/
def perturbCoefficient (b : ℕ) (μ : ℂ) (T S : PlanePolynomial) (i : Fin 2) : PlanePolynomial :=
  imaginaryPolynomial (C μ * T * conjugatePolynomial S * pderiv i (shearedCoordinate b))

/-- Equation (5.1) before padding, in the original coordinates. -/
def unpaddedCoefficient (b : ℕ) (μ ε : ℂ) (T S : PlanePolynomial) (i : Fin 2) : PlanePolynomial :=
  baseCoefficient b S i - C ε * perturbCoefficient b μ T S i

/-- The exact coefficients `(E,G)` of the padded §5 one-form. The vector field
is `(-G,E)`, which has the same maximum degree. -/
def paddedCoefficients (b D : ℕ) (μ ε : ℂ) (T S : PlanePolynomial) : PlanePolynomial × PlanePolynomial :=
  (unpaddedCoefficient b μ ε T S 0 + C (ε^2) * X 0^D, unpaddedCoefficient b μ ε T S 1)

private theorem dH_degree {b : ℕ} (hb : 2 ≤ b) (i : Fin 2) :
    (pderiv i (shearedEnergy b)).totalDegree ≤ 2 * b - 1 := by
  simpa only [shearedEnergy_degree hb] using totalDegree_pderiv_le i (shearedEnergy b)

private theorem dZ_degree {b : ℕ} (hb : 2 ≤ b) (i : Fin 2) :
    (pderiv i (shearedCoordinate b)).totalDegree ≤ b - 1 :=
  (totalDegree_pderiv_le _ _).trans (Nat.sub_le_sub_right (shearedCoordinate_degree_le hb) 1)

theorem differentialCoefficient_degree {b : ℕ} (hb : 2 ≤ b) {T : PlanePolynomial}
    (ht : T.totalDegree ≤ 6 * b) (i : Fin 2) : (differentialCoefficient b T i).totalDegree ≤ 7 * b - 1 :=
  (totalDegree_mul _ _).trans (by have hd := dZ_degree hb i; omega)

theorem baseCoefficient_degree {b : ℕ} (hb : 2 ≤ b) {S : PlanePolynomial}
    (hs : S.totalDegree ≤ 6 * b) (i : Fin 2) : (baseCoefficient b S i).totalDegree ≤ 14 * b - 1 := by
  have hSS := totalDegree_mul S (conjugatePolynomial S)
  rw [conjugatePolynomial_totalDegree] at hSS
  exact (totalDegree_mul _ _).trans (by have hd := dH_degree hb i; omega)

theorem perturbCoefficient_degree {b : ℕ} (hb : 2 ≤ b) (μ : ℂ) {T S : PlanePolynomial}
    (ht : T.totalDegree ≤ 6 * b) (hs : S.totalDegree ≤ 6 * b) (i : Fin 2) :
    (perturbCoefficient b μ T S i).totalDegree ≤ 13 * b - 1 := by
  have hT := totalDegree_C_mul_le μ T
  have hST := totalDegree_mul (C μ * T) (conjugatePolynomial S)
  rw [conjugatePolynomial_totalDegree] at hST
  exact (imaginaryPolynomial_degree_le _).trans ((totalDegree_mul _ _).trans
    (by have hd := dZ_degree hb i; omega))

theorem unpaddedCoefficient_degree {b : ℕ} (hb : 2 ≤ b) (μ ε : ℂ) {T S : PlanePolynomial}
    (ht : T.totalDegree ≤ 6 * b) (hs : S.totalDegree ≤ 6 * b) (i : Fin 2) :
    (unpaddedCoefficient b μ ε T S i).totalDegree ≤ 14 * b - 1 :=
  (totalDegree_sub _ _).trans (max_le (baseCoefficient_degree hb hs i)
    ((totalDegree_C_mul_le _ _).trans ((perturbCoefficient_degree hb μ ht hs i).trans (by omega))))

/-- The exact physical degree at nonzero perturbation, for the frozen padding.
No cancellation at degree `D` is possible. -/
theorem paddedCoefficients_degree {D : ℕ} (hD : 28 ≤ D) (μ ε : ℂ) (he : ε ≠ 0)
    {T S : PlanePolynomial} (ht : T.totalDegree ≤ 6 * (D / 14)) (hs : S.totalDegree ≤ 6 * (D / 14)) :
    let F := paddedCoefficients (D / 14) D μ ε T S
    F.1.totalDegree = D ∧ F.2.totalDegree < D := by
  have hb : 2 ≤ D / 14 := by omega
  have hP : (C (ε^2) * (X 0 : PlanePolynomial)^D).totalDegree = D := by
    rw [totalDegree_mul_of_isDomain, totalDegree_C, zero_add, totalDegree_X_pow]
    · exact fun h => he (sq_eq_zero_iff.mp (C_injective (Fin 2) ℂ (h.trans C_0.symm)))
    · exact pow_ne_zero _ (X_ne_zero _)
  have cap (i : Fin 2) : (unpaddedCoefficient (D / 14) μ ε T S i).totalDegree < D :=
    (unpaddedCoefficient_degree hb μ ε ht hs i).trans_lt (by omega)
  dsimp only [paddedCoefficients]
  rw [totalDegree_add_eq_right_of_totalDegree_lt ((cap 0).trans_le hP.ge), hP]
  exact ⟨rfl, cap 1⟩

/-- For `m=b²`, the coefficientwise lift cap of §3 is `4b`, and the
`e=1` energy substitution increases the physical cap to `6b`. -/
theorem quartic_affine_substitution_degree {b : ℕ} (hb : 2 ≤ b) (η : ℂ)
    {L₀ L₁ : PlanePolynomial} (h₀ : L₀.totalDegree ≤ 3 * b + b ^ 2 / b)
    (h₁ : L₁.totalDegree ≤ 3 * b + b ^ 2 / b) :
    (affineEnergySubstitution b η L₀ L₁).totalDegree ≤ 6 * b := by
  have hdiv : b ^ 2 / b = b := by rw [pow_two, Nat.mul_div_cancel _ (by omega)]
  have h := affineEnergySubstitution_degree hb η h₀ h₁
  rw [hdiv] at h
  omega

/-- The degree-`D` padding still works after the exact affine energy
substitution in the two supplied lifts. This is not an existence claim for the lifts. -/
theorem quartic_physical_degree_of_affine_lifts {D : ℕ} (hD : 28 ≤ D) (η μ : ℂ) {ε : ℝ}
    (he : ε ≠ 0) {T₀ T₁ S₀ S₁ : PlanePolynomial}
    (hT₀ : T₀.totalDegree ≤ 4 * (D / 14)) (hT₁ : T₁.totalDegree ≤ 4 * (D / 14))
    (hS₀ : S₀.totalDegree ≤ 4 * (D / 14)) (hS₁ : S₁.totalDegree ≤ 4 * (D / 14)) :
    let b := D / 14
    let T := affineEnergySubstitution b η T₀ T₁
    let S := affineEnergySubstitution b η S₀ S₁
    let F := paddedCoefficients b D μ (ε : ℂ) T S
    F.1.totalDegree = D ∧ F.2.totalDegree < D := by
  dsimp only
  have hb : 2 ≤ D / 14 := by omega
  have adapt {L₀ L₁ : PlanePolynomial} (h₀ : L₀.totalDegree ≤ 4 * (D / 14))
      (h₁ : L₁.totalDegree ≤ 4 * (D / 14)) :
      (affineEnergySubstitution (D / 14) η L₀ L₁).totalDegree ≤ 6 * (D / 14) :=
    (affineEnergySubstitution_degree hb η h₀ h₁).trans (by omega)
  exact paddedCoefficients_degree hD μ (ε : ℂ) (by exact_mod_cast he) (adapt hT₀ hT₁) (adapt hS₀ hS₁)

end SingleResidueQuartic.Lower
