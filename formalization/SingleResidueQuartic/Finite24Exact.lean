module

public import SingleResidueQuartic.Finite24Arithmetic
public import SingleResidueQuartic.LowerFieldRational
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# The exact frozen degree-24 polynomials

All constants are those of v1.0.1 §6. The coefficient tables are not
interpolated from a sampled oval: their construction is the same horizontal
reduction and common shifted trace as in LowerTraceLift, followed by the
actual affine energy substitution. In particular off-unit-fiber values agree.
-/

@[expose] public section
namespace SingleResidueQuartic.Finite24

open SingleResidueQuartic.Lower
open scoped Table Polynomial
open Table

def R : ℚ := 15/8
def etaQ : ℚ := 1 / 2^200
def epsilonQ : ℚ := 1 / 2^750
def widthQ : ℚ := 1 / 2^68
def W : Table := K ⟨0,2⟩ + real R * Table.X

/-- Constant and slope of the *same* affine input B(Z,t). -/
def B0 : Table := -((W^2-real (1/256))*(W^2-real 1))
def B1 : Table := -((real (1/128)-real (1/256)*W)*(W^2-real 1) +
  (real 2+real (1/16)*W)*(W^2-real (1/256)))

/-- A=w^9 B_Z includes the R from differentiation in the unscaled Z. -/
def A0 : Table := W^9 * dx B0
def A1 : Table := W^9 * dx B1

noncomputable section

theorem asPoly_add (p q : Table) : asPoly (p+q) = asPoly p + asPoly q :=
  eval_add .. 
theorem asPoly_mul (p q : Table) : asPoly (p*q) = asPoly p * asPoly q :=
  eval_mul ..

private theorem pencil_two (t : ℂ) :
    pencil 2 t = -((Polynomial.X^2-Polynomial.C (1/256))*(Polynomial.X^2-1)) -
      Polynomial.C t*((Polynomial.C (1/128)-Polynomial.C (1/256)*Polynomial.X)*
          (Polynomial.X^2-1) +
        (Polynomial.C 2+Polynomial.C (1/16)*Polynomial.X)*(Polynomial.X^2-Polynomial.C (1/256))) := by
  have h0 : (Finset.range 2).erase 0 = {1} := by decide
  have h1 : (Finset.range 2).erase 1 = {0} := by decide
  apply Polynomial.funext
  intro w
  simp [pencil, denominator, numerator, Finset.prod_range_succ, Finset.sum_range_succ,
    pairFactor, radius, asymmetry, h0, h1]
  ring

private theorem W_exact : asPoly W = circleCoordinate R := by
  have hc : toComplex (⟨0,2⟩ : QI) = 2 * Complex.I := by
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]
  simp [asPoly, W, circleCoordinate, hc]

theorem B_input (t : ℂ) :
    circleDenominator 2 R t = asPoly B0 + Polynomial.C t * asPoly B1 := by
  rw [circleDenominator, pencil_two]
  simp only [B0, B1, asPoly, eval_neg, eval_add, eval_sub, eval_mul, eval_pow,
    eval_real, RingHom.comp_apply, toComplex_real, Rat.cast_one, Rat.cast_div,
    Rat.cast_ofNat, Polynomial.C_1, Polynomial.sub_comp, Polynomial.neg_comp,
    Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.C_comp, Polynomial.one_comp]
  change _ = -((asPoly W^2-Polynomial.C (1/256))*(asPoly W^2-1)) +
    Polynomial.C t * -((Polynomial.C (1/128)-Polynomial.C (1/256)*asPoly W)*
      (asPoly W^2-1)+(Polynomial.C 2+Polynomial.C (1/16)*asPoly W)*
        (asPoly W^2-Polynomial.C (1/256)))
  rw [W_exact]
  ring

theorem A_input (t : ℂ) :
    circleNumerator 2 9 R t = asPoly A0 + Polynomial.C t * asPoly A1 := by
  rw [circleNumerator_eq, B_input, Polynomial.derivative_add, Polynomial.derivative_C_mul]
  simp only [A0, A1, asPoly_mul, ← derivative_asPoly]
  have hW : asPoly (W^9) = circleCoordinate R ^ 9 := by
    exact (eval_pow ..).trans (congrArg (·^9) W_exact)
  rw [hW]
  ring

end

-- The recursive terms below exactly mirror the pinned lift.
def powerLift (j : ℕ) : Table :=
  if 4 ≤ j then
    real 2 * Table.Y * powerLift (j-2) - Table.Y^2 * powerLift (j-4) -
      powerLift (j-4+2) + powerLift (j-4)
  else Table.X^j
termination_by j
decreasing_by all_goals omega

def splitLift (c : QI) : ℕ → Table × Table
  | 0 => (real 1, [])
  | k+1 =>
    let (f,g) := splitLift c k
    (Table.X*f+K c*(real 1-Table.X^2)*g, Table.X*g+K c*f)

def horizontalLift (k : ℕ) (p : Table) : Table :=
  sumRange (k+1) (fun j => K (coeffX p j) * powerLift j)

def circleLift (c : QI) (k : ℕ) : Table :=
  if k=0 then real 1 else
    horizontalLift k (splitLift c k).1 +
      (Table.Y-Table.X^2) * horizontalLift (k-1) (splitLift c k).2

def basisLift (j : ℕ) : Table :=
  if 6 ≤ j then circleLift qi (j-6) else circleLift (-qi) (6-j)

def traceLift (p : Table) : Table :=
  sumRange 13 (fun j => K (coeffX p j) * basisLift j)

def H : Table := Table.X^2 + (Table.Y-Table.X^2)^2
def Z : Table := Table.X + K qi * (Table.Y-Table.X^2)

/-- Coefficients after the actual fixed η substitution, not the η=0 lift. -/
def specialize (p₀ p₁ : Table) : Table :=
  traceLift p₀ + real (1/etaQ)*(H-real 1)*traceLift p₁

def STable : Table := specialize B0 B1
def TTable : Table := specialize A0 A1

noncomputable section

theorem asPlane_add (p q : Table) : asPlane (p+q) = asPlane p+asPlane q := eval_add ..
theorem asPlane_mul (p q : Table) : asPlane (p*q) = asPlane p*asPlane q := eval_mul ..

theorem powerLift_exact (j : ℕ) : asPlane (powerLift j) = liftPower 2 j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [powerLift, liftPower_eq]
    by_cases h : 4 ≤ j
    · rw [ite_eq_left h, ite_eq_left (by omega : 2 ≤ 2 ∧ 2*2 ≤ j)]
      simp only [asPlane, eval_add, eval_sub, eval_mul, eval_pow, eval_real, eval_Y,
        RingHom.comp_apply, toComplex_real, Rat.cast_ofNat]
      change _ * asPlane (powerLift (j-2)) - _ * asPlane (powerLift (j-4)) -
        asPlane (powerLift (j-4+2)) + asPlane (powerLift (j-4)) = _
      rw [ih _ (by omega), ih _ (by omega), ih _ (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega : ¬(2 ≤ 2 ∧ 2*2 ≤ j))]
      simp [asPlane]

theorem splitLift_exact (c : QI) (k : ℕ) :
    asPoly (splitLift c k).1 = (splitPower (toComplex c) k).1 ∧
      asPoly (splitLift c k).2 = (splitPower (toComplex c) k).2 := by
  induction k with
  | zero => simp [splitLift, splitPower, asPoly]
  | succ k ih =>
    simp only [splitLift, splitPower]
    constructor
    · simp only [asPoly, eval_add, eval_sub, eval_mul, eval_pow, eval_K, eval_X, eval_real,
        RingHom.comp_apply, toComplex_real, Rat.cast_one, Polynomial.C_1]
      rw [show eval (Polynomial.C.comp toComplex) Polynomial.X 1 (splitLift c k).1 =
        (splitPower (toComplex c) k).1 from ih.1,
        show eval (Polynomial.C.comp toComplex) Polynomial.X 1 (splitLift c k).2 =
        (splitPower (toComplex c) k).2 from ih.2]
    · simp only [asPoly, eval_add, eval_mul, eval_X, eval_K, RingHom.comp_apply]
      rw [show eval (Polynomial.C.comp toComplex) Polynomial.X 1 (splitLift c k).1 =
        (splitPower (toComplex c) k).1 from ih.1,
        show eval (Polynomial.C.comp toComplex) Polynomial.X 1 (splitLift c k).2 =
        (splitPower (toComplex c) k).2 from ih.2]

theorem horizontalLift_exact (k : ℕ) (p : Table) :
    asPlane (horizontalLift k p) = liftHorizontal 2 k (asPoly p) := by
  simp only [horizontalLift, asPlane, eval_sumRange, eval_mul, eval_K,
    RingHom.comp_apply, liftHorizontal, asPoly_coeff]
  apply Finset.sum_congr rfl
  intro j _
  change _ * asPlane (powerLift j) = _
  rw [powerLift_exact]

theorem circleLift_exact (c : QI) (k : ℕ) :
    asPlane (circleLift c k) = liftCirclePower 2 (toComplex c) k := by
  unfold circleLift liftCirclePower
  split_ifs
  · simp [asPlane]
  · simp only [asPlane, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_Y]
    change asPlane (horizontalLift k (splitLift c k).1) +
      shear 2 * asPlane (horizontalLift (k-1) (splitLift c k).2) = _
    rw [horizontalLift_exact, horizontalLift_exact, (splitLift_exact c k).1,
      (splitLift_exact c k).2]

theorem basisLift_exact (j : ℕ) : asPlane (basisLift j) = shiftedBasis 2 6 j := by
  unfold basisLift shiftedBasis
  split_ifs <;> rw [circleLift_exact] <;> simp

theorem traceLift_exact (p : Table) : asPlane (traceLift p) = shiftedLift 2 6 (asPoly p) := by
  simp only [traceLift, asPlane, eval_sumRange, eval_mul, eval_K, RingHom.comp_apply,
    shiftedLift, asPoly_coeff]
  apply Finset.sum_congr rfl
  intro j _
  change _ * asPlane (basisLift j) = _
  rw [basisLift_exact]

@[simp] theorem H_exact : asPlane H = shearedEnergy 2 := by
  simp [asPlane, H, shearedEnergy, shear]

@[simp] theorem Z_exact : asPlane Z = shearedCoordinate 2 := by
  simp [asPlane, Z, shearedCoordinate, shear]

theorem specialize_exact (p₀ p₁ : Table) :
    asPlane (specialize p₀ p₁) = liftedAffine 2 6 (etaQ : ℂ) (asPoly p₀) (asPoly p₁) := by
  unfold specialize liftedAffine affineEnergySubstitution
  simp only [asPlane, eval_add, eval_sub, eval_mul, eval_real, RingHom.comp_apply,
    toComplex_real, Rat.cast_one, one_div, MvPolynomial.C_1]
  rw [Rat.cast_inv]
  change asPlane (traceLift p₀) + MvPolynomial.C ((etaQ : ℂ)⁻¹) *
    (asPlane H-1)*asPlane (traceLift p₁) = _
  rw [traceLift_exact, traceLift_exact, H_exact]

def S : PlanePolynomial := asPlane STable
def T : PlanePolynomial := asPlane TTable

theorem S_exact : S = liftedAffine 2 6 (etaQ : ℂ)
    (circleDenominator 2 R 0) (circleDenominator 2 R 1-circleDenominator 2 R 0) := by
  rw [S, STable, specialize_exact, B_input 0, B_input 1]
  simp

theorem T_exact : T = liftedAffine 2 6 (etaQ : ℂ)
    (circleNumerator 2 9 R 0) (circleNumerator 2 9 R 1-circleNumerator 2 9 R 0) := by
  rw [T, TTable, specialize_exact, A_input 0, A_input 1]
  simp

theorem specialize_degree (p₀ p₁ : Table) : (asPlane (specialize p₀ p₁)).totalDegree ≤ 10 := by
  rw [specialize_exact, liftedAffine]
  exact affineEnergySubstitution_degree (by decide : 2 ≤ 2) _
    (shiftedLift_degree_sharp (by decide : 2 ≤ 2) _)
    (shiftedLift_degree_sharp (by decide : 2 ≤ 2) _)

theorem S_degree_le : S.totalDegree ≤ 10 := specialize_degree B0 B1
theorem T_degree_le : T.totalDegree ≤ 10 := specialize_degree A0 A1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- These are coefficient computations in the exact quadratic algebra; the
kernel checks them even though η has a two-hundred-bit denominator. -/
theorem S_top_table : STable.coeff 9 1 = ⟨-(945:ℚ)/32*2^200, 515*2^200⟩ := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem T_top_table : TTable.coeff 9 1 = ⟨-42975*2^200, 493440*2^200⟩ := by
  decide +kernel

theorem S_top : S.coeff (exponent 9 1) = toComplex ⟨-(945:ℚ)/32*2^200, 515*2^200⟩ := by
  rw [S, asPlane_coeff, S_top_table]

theorem T_top : T.coeff (exponent 9 1) = toComplex ⟨-42975*2^200, 493440*2^200⟩ := by
  rw [T, asPlane_coeff, T_top_table]

private theorem degree_of_top {p : PlanePolynomial}
    (hcap : p.totalDegree ≤ 10) (htop : p.coeff (exponent 9 1) ≠ 0) :
    p.totalDegree = 10 := by
  have h := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr htop)
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, exponent_X, exponent_Y] at h
  omega

theorem S_degree : S.totalDegree = 10 := by
  apply degree_of_top S_degree_le
  rw [S_top]
  intro h
  have hh := congrArg Complex.im h
  norm_num at hh

theorem T_degree : T.totalDegree = 10 := by
  apply degree_of_top T_degree_le
  rw [T_top]
  intro h
  have hh := congrArg Complex.im h
  norm_num at hh

/-- Rationality is for the actual physical lifts, not only for their traces. -/
theorem ST_rational : S ∈ rationalPlanePolynomials ∧ T ∈ rationalPlanePolynomials := by
  have he : (etaQ : ℂ) ∈ gaussianRationals := SubfieldClass.ratCast_mem _ _
  rw [S_exact, T_exact]
  constructor
  · exact liftedAffine_rational 2 6 he (frozen_circle_rational 2 9 R gaussianRationals.zero_mem).2
      (rationalCirclePolynomials.sub_mem (frozen_circle_rational 2 9 R gaussianRationals.one_mem).2
        (frozen_circle_rational 2 9 R gaussianRationals.zero_mem).2)
  · exact liftedAffine_rational 2 6 he (frozen_circle_rational 2 9 R gaussianRationals.zero_mem).1
      (rationalCirclePolynomials.sub_mem (frozen_circle_rational 2 9 R gaussianRationals.one_mem).1
        (frozen_circle_rational 2 9 R gaussianRationals.zero_mem).1)

private theorem dH_cap (i : Fin 2) :
    (MvPolynomial.pderiv i (shearedEnergy 2)).totalDegree ≤ 3 := by
  simpa only [shearedEnergy_degree (by decide : 2 ≤ 2)] using
    (MvPolynomial.totalDegree_pderiv_le i (shearedEnergy 2))

private theorem dZ_cap (i : Fin 2) :
    (MvPolynomial.pderiv i (shearedCoordinate 2)).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_pderiv_le ..).trans
    (Nat.sub_le_sub_right (shearedCoordinate_degree_le (by decide : 2 ≤ 2)) 1)

theorem base_degree_le (i : Fin 2) : (baseCoefficient 2 S i).totalDegree ≤ 23 := by
  unfold baseCoefficient
  have h := MvPolynomial.totalDegree_mul S (conjugatePolynomial S)
  rw [conjugatePolynomial_totalDegree, S_degree] at h
  exact (MvPolynomial.totalDegree_mul ..).trans (by have hd := dH_cap i; omega)

theorem perturb_degree_le (i : Fin 2) : (perturbCoefficient 2 1 T S i).totalDegree ≤ 21 := by
  unfold perturbCoefficient
  rw [MvPolynomial.C_1, one_mul]
  have h := MvPolynomial.totalDegree_mul T (conjugatePolynomial S)
  rw [conjugatePolynomial_totalDegree, S_degree, T_degree] at h
  exact (imaginaryPolynomial_degree_le _).trans
    ((MvPolynomial.totalDegree_mul ..).trans (by have hd := dZ_cap i; omega))

theorem unpadded_degree_le (e : ℂ) (i : Fin 2) :
    (unpaddedCoefficient 2 1 e T S i).totalDegree ≤ 23 := by
  apply (MvPolynomial.totalDegree_sub ..).trans (max_le (base_degree_le i) ?_)
  exact (MvPolynomial.totalDegree_mul ..).trans (by
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (perturb_degree_le i).trans (by decide))

/-- The padding is evaluated at the specified positive rational ε. -/
theorem padded_degree_at_fixed_epsilon :
    let F := paddedCoefficients 2 24 1 (epsilonQ : ℂ) T S
    F.1.totalDegree = 24 ∧ F.2.totalDegree ≤ 23 := by
  have he : (epsilonQ : ℂ) ≠ 0 := by norm_num [epsilonQ]
  have hp : (MvPolynomial.C ((epsilonQ : ℂ)^2) * (MvPolynomial.X 0 : PlanePolynomial)^24).totalDegree = 24 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain, MvPolynomial.totalDegree_C, zero_add,
      MvPolynomial.totalDegree_X_pow]
    · exact fun h => he (sq_eq_zero_iff.mp (MvPolynomial.C_injective (Fin 2) ℂ
        (h.trans MvPolynomial.C_0.symm)))
    · exact pow_ne_zero _ (MvPolynomial.X_ne_zero _)
  dsimp only [paddedCoefficients]
  rw [MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt, hp]
  · exact ⟨rfl, unpadded_degree_le _ _⟩
  · rw [hp]
    exact (unpadded_degree_le _ _).trans_lt (by decide)

def fieldX : RealPlanePolynomial := physicalFieldX 2 24 1 T S (epsilonQ : ℝ)
def fieldY : RealPlanePolynomial := physicalFieldY 2 24 1 T S (epsilonQ : ℝ)

theorem fixed_field_degree : fieldX.totalDegree ≤ 23 ∧ fieldY.totalDegree = 24 := by
  have hr := paddedCoefficients_real 2 24 1 (epsilonQ : ℝ) T S
  have h := padded_degree_at_fixed_epsilon
  rw [fieldX, fieldY, physicalFieldX, physicalFieldY, MvPolynomial.totalDegree_neg,
    totalDegree_realPartPolynomial_of_real hr.2, totalDegree_realPartPolynomial_of_real hr.1,
    Complex.ofReal_ratCast]
  exact ⟨h.2,h.1⟩

theorem fixed_field_rational :
    (∃ P : MvPolynomial (Fin 2) ℚ, MvPolynomial.map (Rat.castHom ℝ) P = fieldX) ∧
    (∃ Q : MvPolynomial (Fin 2) ℚ, MvPolynomial.map (Rat.castHom ℝ) Q = fieldY) := by
  obtain ⟨⟨P,Q,U,hX⟩,⟨P',Q',U',hY⟩⟩ :=
    physicalField_rational 2 24 gaussianRationals.one_mem ST_rational.2 ST_rational.1
  refine ⟨⟨P + MvPolynomial.C epsilonQ * Q + MvPolynomial.C (epsilonQ^2) * U, ?_⟩,
    ⟨P' + MvPolynomial.C epsilonQ * Q' + MvPolynomial.C (epsilonQ^2) * U', ?_⟩⟩
  · simpa [fieldX, map_add, map_mul, MvPolynomial.map_C] using (hX (epsilonQ : ℝ)).symm
  · simpa [fieldY, map_add, map_mul, MvPolynomial.map_C] using (hY (epsilonQ : ℝ)).symm

end
end SingleResidueQuartic.Finite24
