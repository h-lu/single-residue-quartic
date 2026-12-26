module
public import SingleResidueQuartic.Numerals
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Contour.Residue.Quotient

/-!
# The rational pencil of §§4–5

Indices run from `0` to `n-1`, so index `j` here is index `j+1` in the paper.
The rational polynomial `numerator` is the pole-cleared `D_g g`, not an interpolant.
-/

open scoped BigOperators Polynomial
open Polynomial

@[expose] public section

namespace SingleResidueQuartic.Lower

/-- The radius `16^(j+1-n)` in exact rational arithmetic. -/
def radius (n j : ℕ) : ℚ := 16 ^ (j + 1) / 16 ^ n

/-- The asymmetry `(-1)^(j+1)/32` of pair `j`. -/
def asymmetry (j : ℕ) : ℚ := (-1) ^ (j + 1) / 32

/-- The square-free pair factor before taking the product over radii. -/
noncomputable def pairFactor (n j : ℕ) : ℚ[X] := X ^ 2 - C ((radius n j) ^ 2)

/-- The denominator `D_g` of the rational function in §4. -/
noncomputable def denominator (n : ℕ) : ℚ[X] := ∏ j ∈ Finset.range n, pairFactor n j

/-- `D_g g` with the positive and negative simple fractions paired. -/
noncomputable def numerator (n : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range n,
    C (2 * radius n j) * (C (radius n j) + C (asymmetry j) * X) *
      ∏ k ∈ (Finset.range n).erase j, pairFactor n k

/-- The exact affine pencil `-D_g - t D_g g`, with rational base coefficients. -/
noncomputable def pencil {K : Type*} [Field K] [CharZero K] (n : ℕ) (t : K) : K[X] :=
  -(denominator n).map (Rat.castHom K) - C t * (numerator n).map (Rat.castHom K)

private theorem pair_monic (n j : ℕ) : (pairFactor n j).Monic := by
  unfold pairFactor
  exact (monic_X_pow 2).sub_of_left ((degree_C_le).trans_lt (by norm_num))

private theorem pair_natDegree (n j : ℕ) : (pairFactor n j).natDegree = 2 := by
  unfold pairFactor
  rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp

theorem denominator_monic (n : ℕ) : (denominator n).Monic :=
  monic_prod_of_monic _ _ fun j _ => pair_monic n j

@[simp] theorem denominator_natDegree (n : ℕ) : (denominator n).natDegree = 2 * n := by
  unfold denominator
  rw [natDegree_prod_of_monic _ _ (fun j _ => pair_monic n j)]
  simp [pair_natDegree, Nat.mul_comm]

theorem numerator_natDegree_le (n : ℕ) : (numerator n).natDegree ≤ 2 * n - 1 := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have he := Finset.card_erase_of_mem hj
  have hjn := Finset.mem_range.mp hj
  have hlin : (C (radius n j) + C (asymmetry j) * X).natDegree ≤ 1 := by
    exact (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))
  calc
    _ ≤ 1 + ∑ k ∈ (Finset.range n).erase j, (pairFactor n k).natDegree :=
      natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans hlin) (natDegree_prod_le _ _)
    _ = 1 + (n - 1) * 2 := by simp [pair_natDegree, he]
    _ = 2 * n - 1 := by omega

@[simp] theorem pencil_natDegree {K : Type*} [Field K] [CharZero K] (n : ℕ) (t : K) :
    (pencil n t).natDegree = 2 * n := by
  by_cases hn : n = 0
  · subst n
    simp [pencil, denominator, numerator]
  have hlt : (C t * (numerator n).map (Rat.castHom K)).natDegree < 2 * n :=
    lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans
      (numerator_natDegree_le n))) (by omega)
  have hd : ((denominator n).map (Rat.castHom K)).natDegree = 2 * n :=
    (natDegree_map_eq_of_injective (Rat.cast_injective (α := K)) _).trans (denominator_natDegree n)
  unfold pencil
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_neg, hd]
  simpa only [natDegree_neg, hd] using hlt

/-- The two complex simple fractions, with the signs of the frozen construction. -/
noncomputable def inverseFunction (n : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n,
    ((1 + (asymmetry j : ℂ)) * (radius n j : ℂ) / (w - (radius n j : ℂ)) -
      (1 - (asymmetry j : ℂ)) * (radius n j : ℂ) / (w + (radius n j : ℂ)))

private theorem eval_pair (n j : ℕ) (w : ℂ) :
    ((pairFactor n j).map (Rat.castHom ℂ)).eval w =
      (w - (radius n j : ℂ)) * (w + (radius n j : ℂ)) := by
  simp [pairFactor]
  ring

theorem eval_pair_ne_zero_of_im_ne_zero {n j : ℕ} {w : ℂ} (hw : w.im ≠ 0) :
    ((pairFactor n j).map (Rat.castHom ℂ)).eval w ≠ 0 := by
  rw [eval_pair]
  apply mul_ne_zero
  · intro h
    simpa using hw (by simpa using congrArg Complex.im h)
  · intro h
    simpa using hw (by simpa using congrArg Complex.im h)

/-- Clearing the actual poles gives the rational polynomial `numerator`. -/
theorem eval_numerator {n : ℕ} {w : ℂ} (hw : w.im ≠ 0) :
    ((numerator n).map (Rat.castHom ℂ)).eval w =
      ((denominator n).map (Rat.castHom ℂ)).eval w * inverseFunction n w := by
  classical
  let d := fun k => ((pairFactor n k).map (Rat.castHom ℂ)).eval w
  have hD : ((denominator n).map (Rat.castHom ℂ)).eval w = ∏ k ∈ Finset.range n, d k := by
    simp only [denominator, Polynomial.map_prod, eval_prod, d]
  rw [hD, inverseFunction, Finset.mul_sum]
  simp only [numerator, Polynomial.map_sum, eval_finsetSum, Polynomial.map_mul, Polynomial.map_add,
    map_C, map_X, Polynomial.map_prod, eval_mul, eval_add, eval_C, eval_X, eval_prod,
    Rat.coe_castHom, Rat.cast_mul, Rat.cast_ofNat]
  apply Finset.sum_congr rfl
  intro j hj
  change _ * (∏ k ∈ (Finset.range n).erase j, d k) = _
  rw [← Finset.mul_prod_erase _ _ hj, show d j = _ from eval_pair n j w]
  have hm : w - (radius n j : ℂ) ≠ 0 := by
    intro h
    exact hw (by simpa using congrArg Complex.im h)
  have hp : w + (radius n j : ℂ) ≠ 0 := by
    intro h
    exact hw (by simpa using congrArg Complex.im h)
  field_simp
  ring

/-- The equation of the pencil on a nonreal point. -/
theorem eval_pencil {n : ℕ} {w t : ℂ} (hw : w.im ≠ 0) :
    (pencil n t).eval w =
      -((denominator n).map (Rat.castHom ℂ)).eval w * (1 + t * inverseFunction n w) := by
  simp only [pencil, eval_sub, eval_neg, eval_mul, eval_C, eval_numerator hw]
  ring

/-- The circle-coordinate substitution in §5, `w = 2i + R Z`. -/
noncomputable def circleCoordinate (R : ℚ) : ℂ[X] := C (2 * Complex.I) + C (R : ℂ) * X

/-- The denominator input of the transfer in §3. -/
noncomputable def circleDenominator (n : ℕ) (R : ℚ) (t : ℂ) : ℂ[X] :=
  (pencil n t).comp (circleCoordinate R)

/-- The numerator input of the transfer in §3. -/
noncomputable def circleNumerator (n N : ℕ) (R : ℚ) (t : ℂ) : ℂ[X] :=
  C (R : ℂ) * circleCoordinate R ^ N * (pencil n t).derivative.comp (circleCoordinate R)

theorem circleCoordinate_natDegree_le (R : ℚ) : (circleCoordinate R).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans
    (max_le (by rw [natDegree_C]; omega) ((natDegree_C_mul_le _ _).trans (by simp)))

theorem circleDenominator_natDegree_le (n : ℕ) (R : ℚ) (t : ℂ) :
    (circleDenominator n R t).natDegree ≤ 2 * n := by
  unfold circleDenominator
  apply natDegree_comp_le.trans
  rw [pencil_natDegree]
  simpa using Nat.mul_le_mul_left (2 * n) (circleCoordinate_natDegree_le R)

theorem circleNumerator_natDegree_le (n N : ℕ) (R : ℚ) (t : ℂ) :
    (circleNumerator n N R t).natDegree ≤ N + (2 * n - 1) := by
  apply natDegree_mul_le_of_le
  · exact (natDegree_C_mul_le _ _).trans (by
      rw [natDegree_pow]
      simpa using Nat.mul_le_mul_left N (circleCoordinate_natDegree_le R))
  · exact natDegree_comp_le.trans (calc
      _ ≤ (pencil n t).derivative.natDegree * 1 :=
        Nat.mul_le_mul_left _ (circleCoordinate_natDegree_le R)
      _ ≤ 2 * n - 1 := by simpa only [pencil_natDegree, Nat.mul_one] using natDegree_derivative_le (pencil n t))

/-- Both circle inputs are affine in the *same* parameter `t`, as required by §3. -/
theorem circle_inputs_affine (n N : ℕ) (R : ℚ) :
    ∃ A₀ A₁ B₀ B₁ : ℂ[X], ∀ t : ℂ,
      circleNumerator n N R t = A₀ + C t * A₁ ∧ circleDenominator n R t = B₀ + C t * B₁ := by
  let P₀ : ℂ[X] := -(denominator n).map (Rat.castHom ℂ)
  let P₁ : ℂ[X] := -(numerator n).map (Rat.castHom ℂ)
  let W := circleCoordinate R
  let L := C (R : ℂ) * W ^ N
  have hP (t : ℂ) : pencil n t = P₀ + C t * P₁ := by simp [pencil, P₀, P₁, sub_eq_add_neg]
  refine ⟨L * P₀.derivative.comp W, L * P₁.derivative.comp W, P₀.comp W, P₁.comp W, fun t => ⟨?_, ?_⟩⟩
  · change L * (pencil n t).derivative.comp W = _
    rw [hP, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      add_comp, mul_comp, C_comp, mul_add]
    ring
  · simp only [circleDenominator, hP, add_comp, mul_comp, C_comp, W]

/-- The exact `A = w^N B_Z` identity, including the `R` in the paper's numerator. -/
theorem circleNumerator_eq (n N : ℕ) (R : ℚ) (t : ℂ) :
    circleNumerator n N R t = circleCoordinate R ^ N * (circleDenominator n R t).derivative := by
  unfold circleNumerator circleDenominator
  rw [derivative_comp]
  have h : (circleCoordinate R).derivative = C (R : ℂ) := by simp [circleCoordinate]
  rw [h]
  ring

/-- For an actual simple root of the circle pencil, the circle-coordinate residue
is the power of its physical `w`-coordinate, not the power of `Z`. -/
theorem circle_residue {n N : ℕ} {R : ℚ} {t z : ℂ}
    (hz : (circleDenominator n R t).eval z = 0)
    (hs : (circleDenominator n R t).derivative.eval z ≠ 0) :
    TauCeti.Contour.residue
      (fun x => (circleNumerator n N R t).eval x / (circleDenominator n R t).eval x) z =
      (2 * Complex.I + (R : ℂ) * z) ^ N := by
  have hb := (circleDenominator n R t).hasDerivAt z
  have analyticEval (p : ℂ[X]) : AnalyticAt ℂ (fun x => p.eval x) z :=
    AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p z (Set.mem_univ z)
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero
    (analyticEval _) (analyticEval _) hz (by rwa [hb.deriv])]
  rw [hb.deriv, circleNumerator_eq, eval_mul, eval_pow, mul_div_cancel_right₀ _ hs]
  simp [circleCoordinate]

/-- The degree allocation of §5 fits the hypotheses on the two circle inputs of §3.
This is a `Z`-degree bound, not a claim about a moved pole on a physical oval. -/
theorem circle_input_degrees (b : ℕ) (hb : 2 ≤ b) (R : ℚ) (t : ℂ) :
    let m := b ^ 2
    let n := m / 2
    (circleDenominator n R t).natDegree ≤ 2 * m ∧
      (circleNumerator n m R t).natDegree < 2 * m := by
  dsimp only
  have hm : 0 < b ^ 2 := pow_pos (by omega) _
  constructor
  · exact (circleDenominator_natDegree_le ..).trans (by omega)
  · exact lt_of_le_of_lt (circleNumerator_natDegree_le ..) (by omega)

end SingleResidueQuartic.Lower
