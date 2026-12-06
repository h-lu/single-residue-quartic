module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Characteristic-Zero Jacobian Criterion for Algebraic Independence

This module defines the formal Jacobian matrix `jacobiMatrix F` of a square multivariate polynomial
system `F : Fin R → MvPolynomial (Fin R) K` and proves the characteristic-zero Jacobian criterion:
if `F` is algebraically independent over a field `K` of characteristic `0`, then
`(jacobiMatrix F).det ≠ 0`.

## Main definitions

* `PaperLib.AlgebraicGeometry.jacobiMatrix`: the `R × R` formal Jacobian matrix
  `(∂ F_i / ∂ X_j)_{i, j}` of a square polynomial system `F : Fin R → MvPolynomial (Fin R) K`.

## Main results

* `PaperLib.AlgebraicGeometry.det_jacobiMatrix_ne_zero_of_algIndependent`: over a field of
  characteristic `0`, algebraic independence of `F : Fin R → MvPolynomial (Fin R) K` implies
  `(jacobiMatrix F).det ≠ 0`.

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics **8**,
  Cambridge University Press, 1986, Section 26 (Differentials and the Jacobian Criterion).
* N. Bourbaki, *Algebra II*, Chapters 4–7, Springer, 1990, Chapter V, §16.
-/

public section

namespace PaperLib

namespace AlgebraicGeometry

open MvPolynomial Matrix

/-- The `R × R` formal Jacobian matrix `(∂ F_i / ∂ X_j)` of a square polynomial system
`F : Fin R → MvPolynomial (Fin R) K`. -/
noncomputable def jacobiMatrix {K : Type*} [CommRing K] {R : ℕ}
    (F : Fin R → MvPolynomial (Fin R) K) :
    Matrix (Fin R) (Fin R) (MvPolynomial (Fin R) K) :=
  Matrix.of fun i j ↦ MvPolynomial.pderiv j (F i)

@[simp]
theorem jacobiMatrix_apply {K : Type*} [CommRing K] {R : ℕ}
    (F : Fin R → MvPolynomial (Fin R) K) (i j : Fin R) :
    jacobiMatrix F i j = MvPolynomial.pderiv j (F i) := by
  simp [jacobiMatrix]

private lemma pderiv_aeval {K : Type*} [CommRing K] {σ τ : Type*} [Fintype σ]
    (g : σ → MvPolynomial τ K) (P : MvPolynomial σ K) (j : τ) :
    pderiv j (MvPolynomial.aeval (R := K) g P) =
      ∑ k : σ, MvPolynomial.aeval (R := K) g (pderiv k P) * pderiv j (g k) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p l hp =>
    simp only [map_mul, aeval_X, pderiv_mul, hp, Finset.sum_mul]
    have h1 :
        ∑ k : σ, MvPolynomial.aeval (R := K) g (pderiv k p) * pderiv j (g k) * g l =
          ∑ k : σ, MvPolynomial.aeval (R := K) g (pderiv k p) * g l * pderiv j (g k) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 :
        ∑ k : σ,
            MvPolynomial.aeval (R := K) g p *
              MvPolynomial.aeval (R := K) g (pderiv k (X l : MvPolynomial σ K)) *
              pderiv j (g k) =
          MvPolynomial.aeval (R := K) g p * pderiv j (g l) := by
      rw [Finset.sum_eq_single l]
      · simp
      · intro k _ hkl
        simp [pderiv_X_of_ne (R := K) (Ne.symm hkl)]
      · intro hl
        exact (hl (Finset.mem_univ l)).elim
    rw [h1, ← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_add, map_mul, aeval_X]
    ring

private lemma totalDegree_aeval_le {K : Type*} [CommRing K] {σ τ : Type*}
    (g : σ → MvPolynomial τ K) {Δ : ℕ} (hg : ∀ s, (g s).totalDegree ≤ Δ)
    (P : MvPolynomial σ K) :
    (MvPolynomial.aeval (R := K) g P).totalDegree ≤ Δ * P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ s ∈ m.support, ((g s) ^ (m s)).totalDegree
        ≤ ∑ s ∈ m.support, m s * (g s).totalDegree :=
      Finset.sum_le_sum fun s _ ↦ totalDegree_pow _ _
    _ ≤ ∑ s ∈ m.support, m s * Δ :=
      Finset.sum_le_sum fun s _ ↦ Nat.mul_le_mul_left _ (hg s)
    _ = Δ * (m.sum fun _ e ↦ e) := by
      rw [Finsupp.sum, ← Finset.sum_mul, mul_comm]
    _ ≤ Δ * P.totalDegree :=
      Nat.mul_le_mul_left Δ (Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hm)

private lemma exists_choose_lt_choose_succ (R Δ : ℕ) :
    ∃ D : ℕ, (Δ * D + R).choose R < (D + (R + 1)).choose (R + 1) := by
  let D : ℕ := (R + 1) * (Δ + R + 1) ^ R + 1
  refine ⟨D, ?_⟩
  have hD_pos : 1 ≤ D := by omega
  have h1 : (Δ * D + R).choose R * R.factorial ≤ (Δ * D + R) ^ R := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have h2 : D ^ (R + 1) ≤ (D + (R + 1)).choose (R + 1) * (R + 1).factorial := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hpow : ∀ k : ℕ, D ^ k ≤ (D + k).descFactorial k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← Nat.add_assoc, Nat.succ_descFactorial_succ, pow_succ']
        exact Nat.mul_le_mul (by omega) ih
    exact hpow (R + 1)
  have hbase : Δ * D + R ≤ (Δ + R + 1) * D := by
    have : R ≤ (R + 1) * D := by
      calc
        R ≤ R + 1 := Nat.le_succ R
        _ = (R + 1) * 1 := (mul_one _).symm
        _ ≤ (R + 1) * D := Nat.mul_le_mul_left _ hD_pos
    nlinarith
  have hstrict : (R + 1) * (Δ * D + R) ^ R < D ^ (R + 1) := by
    calc
      (R + 1) * (Δ * D + R) ^ R ≤ (R + 1) * ((Δ + R + 1) * D) ^ R :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase R)
      _ = ((R + 1) * (Δ + R + 1) ^ R) * D ^ R := by rw [mul_pow]; ring
      _ < D * D ^ R := by
        refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos (by omega) R)
        dsimp [D]
        omega
      _ = D ^ (R + 1) := (pow_succ' D R).symm
  have hmul :
      (Δ * D + R).choose R * (R + 1).factorial <
        (D + (R + 1)).choose (R + 1) * (R + 1).factorial := by
    calc
      (Δ * D + R).choose R * (R + 1).factorial
          = (R + 1) * ((Δ * D + R).choose R * R.factorial) := by
        rw [Nat.factorial_succ]; ring
      _ ≤ (R + 1) * (Δ * D + R) ^ R := Nat.mul_le_mul_left _ h1
      _ < D ^ (R + 1) := hstrict
      _ ≤ (D + (R + 1)).choose (R + 1) * (R + 1).factorial := h2
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma exists_poly_relation_with_var {K : Type*} [Field K] {R : ℕ}
    (F : Fin R → MvPolynomial (Fin R) K) (i : Fin R) :
    ∃ Q : Polynomial (MvPolynomial (Fin R) K),
      Q ≠ 0 ∧ Q.eval₂ (MvPolynomial.aeval (R := K) F).toRingHom (X i) = 0 := by
  classical
  let g : Option (Fin R) → MvPolynomial (Fin R) K := Option.elim' (X i) F
  let Δ : ℕ := 1 + Finset.univ.sup fun s : Option (Fin R) ↦ (g s).totalDegree
  have hg : ∀ s : Option (Fin R), (g s).totalDegree ≤ Δ := fun s ↦ by
    have hle := Finset.le_sup (f := fun s : Option (Fin R) ↦ (g s).totalDegree) (Finset.mem_univ s)
    dsimp [Δ]
    omega
  obtain ⟨D, hD⟩ := exists_choose_lt_choose_succ R Δ
  let Φ : restrictTotalDegree (Option (Fin R)) K D →ₗ[K]
      restrictTotalDegree (Fin R) K (Δ * D) :=
    { toFun := fun P ↦
        ⟨MvPolynomial.aeval (R := K) g P.1, (mem_restrictTotalDegree _ _ _).mpr <|
          (totalDegree_aeval_le g hg P.1).trans
            (Nat.mul_le_mul_left Δ ((mem_restrictTotalDegree _ _ _).mp P.2))⟩
      map_add' := fun P Q ↦ Subtype.ext (map_add _ P.1 Q.1)
      map_smul' := fun c P ↦ Subtype.ext (map_smul _ c P.1) }
  have hfin_dom : Module.finrank K (restrictTotalDegree (Option (Fin R)) K D) =
      (D + (R + 1)).choose (R + 1) := by
    rw [TauCeti.finrank_restrictTotalDegree]
    simp
  have hfin_cod : Module.finrank K (restrictTotalDegree (Fin R) K (Δ * D)) =
      (Δ * D + R).choose R := by
    rw [TauCeti.finrank_restrictTotalDegree]
    simp
  have hfin_lt : Module.finrank K (restrictTotalDegree (Fin R) K (Δ * D)) <
      Module.finrank K (restrictTotalDegree (Option (Fin R)) K D) := by
    rw [hfin_dom, hfin_cod]
    exact hD
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨⟨P, hPdeg⟩, hPker, hPne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hP0 : P ≠ 0 := fun h ↦ hPne (Subtype.ext h)
  have hPev : MvPolynomial.aeval (R := K) g P = 0 := congrArg Subtype.val hPker
  let Q : Polynomial (MvPolynomial (Fin R) K) := (optionEquivLeft K (Fin R)) P
  have hQne : Q ≠ 0 := by
    intro h0
    exact hP0 ((optionEquivLeft K (Fin R)).injective (h0.trans (map_zero _).symm))
  refine ⟨Q, hQne, ?_⟩
  have hcomp : ∀ R₀ : MvPolynomial (Option (Fin R)) K,
      Polynomial.eval₂ (MvPolynomial.aeval (R := K) F).toRingHom (X i)
          (optionEquivLeft K (Fin R) R₀) =
        MvPolynomial.aeval (R := K) g R₀ := fun R₀ ↦ by
    induction R₀ using MvPolynomial.induction_on with
    | C a =>
      simp [optionEquivLeft_C]
    | add p q hp hq =>
      rw [map_add, Polynomial.eval₂_add, map_add, hp, hq]
    | mul_X p s hp =>
      cases s with
      | none =>
        rw [map_mul, optionEquivLeft_X_none, Polynomial.eval₂_mul, Polynomial.eval₂_X, hp,
          map_mul, aeval_X]
        rfl
      | some k =>
        rw [map_mul, optionEquivLeft_X_some, Polynomial.eval₂_mul, Polynomial.eval₂_C, hp,
          map_mul, aeval_X]
        simp [g]
  rw [hcomp P, hPev]

private noncomputable def pderivCoeffEval {K : Type*} [CommRing K] {R : ℕ}
    (F : Fin R → MvPolynomial (Fin R) K) (k i : Fin R)
    (Q : Polynomial (MvPolynomial (Fin R) K)) : MvPolynomial (Fin R) K :=
  Q.sum fun n c ↦ MvPolynomial.aeval (R := K) F (pderiv k c) * X i ^ n

private lemma pderivCoeffEval_add {K : Type*} [CommRing K] {R : ℕ}
    (F : Fin R → MvPolynomial (Fin R) K) (k i : Fin R)
    (p q : Polynomial (MvPolynomial (Fin R) K)) :
    pderivCoeffEval F k i (p + q) = pderivCoeffEval F k i p + pderivCoeffEval F k i q := by
  classical
  let f : ℕ → MvPolynomial (Fin R) K → MvPolynomial (Fin R) K :=
    fun n c ↦ MvPolynomial.aeval (R := K) F (pderiv k c) * X i ^ n
  let S : Finset ℕ := p.support ∪ q.support
  have h1 : pderivCoeffEval F k i (p + q) = ∑ n ∈ S, f n ((p + q).coeff n) :=
    Finset.sum_subset (Polynomial.support_add.trans le_rfl) fun n _ hn ↦ by
      rw [Polynomial.notMem_support_iff.mp hn]; simp
  have h2 : pderivCoeffEval F k i p = ∑ n ∈ S, f n (p.coeff n) :=
    Finset.sum_subset Finset.subset_union_left fun n _ hn ↦ by
      rw [Polynomial.notMem_support_iff.mp hn]; simp
  have h3 : pderivCoeffEval F k i q = ∑ n ∈ S, f n (q.coeff n) :=
    Finset.sum_subset Finset.subset_union_right fun n _ hn ↦ by
      rw [Polynomial.notMem_support_iff.mp hn]; simp
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [f, map_add, add_mul]

private lemma pderivCoeffEval_monomial {K : Type*} [CommRing K] {R : ℕ}
    (F : Fin R → MvPolynomial (Fin R) K) (k i : Fin R)
    (n : ℕ) (c : MvPolynomial (Fin R) K) :
    pderivCoeffEval F k i (Polynomial.monomial n c) =
      MvPolynomial.aeval (R := K) F (pderiv k c) * X i ^ n := by
  classical
  unfold pderivCoeffEval Polynomial.sum
  by_cases hc : c = 0
  · subst hc
    simp
  · rw [Polynomial.support_monomial n hc, Finset.sum_singleton, Polynomial.coeff_monomial_same]

private lemma pderiv_eval₂_poly {K : Type*} [CommRing K] {R : ℕ}
    (F : Fin R → MvPolynomial (Fin R) K)
    (Q : Polynomial (MvPolynomial (Fin R) K)) (i j : Fin R) :
    pderiv j (Q.eval₂ (MvPolynomial.aeval (R := K) F).toRingHom (X i)) =
      (∑ k : Fin R, pderivCoeffEval F k i Q * pderiv j (F k)) +
        Q.derivative.eval₂ (MvPolynomial.aeval (R := K) F).toRingHom (X i) *
          (if i = j then 1 else 0) := by
  classical
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, map_add, pderivCoeffEval_add, add_mul, Finset.sum_add_distrib,
      hp, hq]
    ring
  | monomial n c =>
    rw [Polynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pderiv_mul,
      pderiv_aeval, pderiv_pow, pderiv_X, Pi.single_apply, Finset.sum_mul]
    have hsum :
        (∑ k : Fin R, pderivCoeffEval F k i (Polynomial.monomial n c) * pderiv j (F k)) =
          ∑ k : Fin R,
            MvPolynomial.aeval (R := K) F (pderiv k c) * pderiv j (F k) * X i ^ n := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pderivCoeffEval_monomial]
      ring
    rw [hsum, Polynomial.derivative_monomial, Polynomial.eval₂_monomial]
    simp only [RingHom.coe_coe, map_mul, map_natCast]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      ring
    · simp only [hij, ↓reduceIte, mul_zero, add_zero]

/-- **Characteristic-zero Jacobian criterion**: over a field `K` of characteristic `0`, if the
polynomials `F : Fin R → MvPolynomial (Fin R) K` are algebraically independent (i.e. `aeval F` is
injective), then their formal Jacobian determinant `(jacobiMatrix F).det` is nonzero. -/
theorem det_jacobiMatrix_ne_zero_of_algIndependent {K : Type*} [Field K] [CharZero K] {R : ℕ}
    (F : Fin R → MvPolynomial (Fin R) K)
    (hind : Function.Injective (MvPolynomial.aeval (R := K) F)) :
    (jacobiMatrix F).det ≠ 0 := by
  classical
  have hmin : ∀ i : Fin R,
      ∃ Q : Polynomial (MvPolynomial (Fin R) K),
        Q.eval₂ (MvPolynomial.aeval (R := K) F).toRingHom (X i) = 0 ∧
          Q.derivative.eval₂ (MvPolynomial.aeval (R := K) F).toRingHom (X i) ≠ 0 := fun i ↦ by
    let P : ℕ → Prop := fun d ↦
      ∃ Q : Polynomial (MvPolynomial (Fin R) K),
        Q ≠ 0 ∧ Q.natDegree = d ∧ Q.eval₂ (MvPolynomial.aeval (R := K) F).toRingHom (X i) = 0
    have hex : ∃ d, P d := by
      obtain ⟨Q, hQne, hQ0⟩ := exists_poly_relation_with_var F i
      exact ⟨Q.natDegree, Q, hQne, rfl, hQ0⟩
    let d₀ := Nat.find hex
    obtain ⟨Q, hQne, hQdeg, hQ0⟩ := Nat.find_spec hex
    have hQdeg' : Q.natDegree = d₀ := hQdeg
    have hd₀_pos : 1 ≤ d₀ := by
      by_contra hlt
      have hd0 : d₀ = 0 := by omega
      have hQconst : Q = Polynomial.C (Q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (hQdeg'.trans hd0)
      have hcne : Q.coeff 0 ≠ 0 := fun hc0 ↦ hQne (by rw [hQconst, hc0, map_zero])
      rw [hQconst, Polynomial.eval₂_C] at hQ0
      exact hcne (hind (hQ0.trans (map_zero _).symm))
    have hderiv_ne : Q.derivative ≠ 0 := by
      intro hd0
      have hlead : Q.derivative.coeff (d₀ - 1) = 0 := by rw [hd0]; simp
      rw [Polynomial.coeff_derivative] at hlead
      have hsub : d₀ - 1 + 1 = d₀ := by omega
      rw [hsub, ← hQdeg', ← Polynomial.leadingCoeff] at hlead
      have hcast_ne : ((d₀ : ℕ) : MvPolynomial (Fin R) K) ≠ 0 := by
        rw [← C_eq_natCast]
        exact fun hc ↦ (Nat.cast_ne_zero.mpr (by omega) : (d₀ : K) ≠ 0)
          (C_injective (Fin R) K (hc.trans (map_zero C).symm))
      have hlc_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
      have hmul : Q.leadingCoeff * ((d₀ : ℕ) : MvPolynomial (Fin R) K) = 0 := by
        have hcast :
            ((d₀ - 1 : ℕ) : MvPolynomial (Fin R) K) + 1 = (d₀ : MvPolynomial (Fin R) K) := by
          exact_mod_cast hsub
        rwa [hQdeg', hcast] at hlead
      exact mul_ne_zero hlc_ne hcast_ne hmul
    have hderiv_deg : Q.derivative.natDegree < d₀ := by
      have hle := Polynomial.natDegree_derivative_le Q
      omega
    refine ⟨Q, hQ0, fun hder0 ↦ Nat.find_min hex hderiv_deg ⟨Q.derivative, hderiv_ne, rfl, hder0⟩⟩
  choose Q hQ0 hQder using hmin
  let M : Matrix (Fin R) (Fin R) (MvPolynomial (Fin R) K) :=
    Matrix.of fun i k ↦ pderivCoeffEval F k i (Q i)
  let c : Fin R → MvPolynomial (Fin R) K :=
    fun i ↦ -((Q i).derivative.eval₂ (MvPolynomial.aeval (R := K) F).toRingHom (X i))
  have hmul : M * jacobiMatrix F = Matrix.diagonal c := by
    apply Matrix.ext
    intro i j
    have hp := pderiv_eval₂_poly F (Q i) i j
    rw [hQ0 i, map_zero] at hp
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [M, jacobiMatrix_apply, of_apply, c]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one] at hp ⊢
      exact eq_neg_of_add_eq_zero_left hp.symm
    · simp only [hij, ↓reduceIte, mul_zero, add_zero] at hp ⊢
      exact hp.symm
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_diagonal] at hdet
  have hprod_ne : (∏ i : Fin R, c i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ neg_ne_zero.mpr (hQder i)
  intro hdet0
  rw [hdet0, mul_zero] at hdet
  exact hprod_ne hdet.symm

end AlgebraicGeometry

end PaperLib
