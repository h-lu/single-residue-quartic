module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.JacobianCriterion
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.MultihomogeneousBezout

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Nonvanishing of the Jacobian Determinant at Isolated Complex Zeros

This module proves that any square complex polynomial system
`F : Fin R → MvPolynomial (Fin R) ℂ` admitting an isolated zero in the Euclidean topology has
algebraically independent components and a non-identically-vanishing formal Jacobian determinant
`(jacobiMatrix F).det ≠ 0`.

Combining with the characteristic-zero Jacobian criterion in
`PaperLib.AlgebraicGeometry.ProjectiveSpace.JacobianCriterion`, the argument proceeds in two steps,
proved unconditionally under standard Lean axioms:

1. **Systems of parameters are algebraically independent**: if `F(0) = 0` and `F` is algebraically
   dependent, comparing finite-dimensional quotients `K[X] / (I^k + m_0^{kN})` shows that no power
   of the maximal ideal at `0` lies in the localized ideal `I_{m_0}`; hence there is a prime ideal
   `P` with `I ≤ P < m_0`.
2. **Euclidean non-isolation of positive-dimensional complex varieties**: for any prime ideal
   `P < vanishingIdeal ℂ {a}` in `ℂ[X_1, ..., X_R]`, Noether normalization, a separating polynomial
   on the finite zero fiber, Gauss's lemma for the minimal polynomial over the UFD polynomial
   subring, continuity of complex roots, Lying Over, and Hilbert's Nullstellensatz construct a
   sequence in `zeroLocus ℂ P \ {a}` converging to `a` in the Euclidean topology.

## Main results

* `PaperLib.AlgebraicGeometry.exists_prime_lt_vanishingIdeal_zero_of_not_injective`: algebraic
  dependence of a system vanishing at `0` produces a prime ideal strictly inside
  `vanishingIdeal K {0}`.
* `PaperLib.AlgebraicGeometry.exists_mem_ball_ne_zeroLocus_of_prime_lt`: every point of a
  positive-dimensional complex irreducible affine variety is a Euclidean accumulation point.
* `PaperLib.AlgebraicGeometry.det_jacobiMatrix_ne_zero_of_isIsolatedZero`: every square complex
  polynomial system admitting an isolated complex zero has `(jacobiMatrix F).det ≠ 0`.
* `PaperLib.AlgebraicGeometry.exists_mem_open_eval_ne_zero`: a nonzero complex polynomial cannot
  vanish identically on a nonempty open subset of `Fin R → ℂ`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969,
  Chapter 11 (Dimension Theory and Systems of Parameters).
* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics **8**,
  Cambridge University Press, 1986, Theorem 14.5.
* I. R. Shafarevich, *Basic Algebraic Geometry 1*, 3rd ed., Springer, 2013, Chapter 1–2.
-/

public section

namespace PaperLib

namespace AlgebraicGeometry

open MvPolynomial Matrix
open scoped Topology

/-! ### 1. Algebraic dependence at `0` forces a prime strictly inside the maximal ideal -/

section AlgebraicDependenceAtZero

private lemma aeval_eq_eval_field {K : Type*} [Field K] {σ : Type*}
    (x : σ → K) (p : MvPolynomial σ K) :
    MvPolynomial.aeval x p = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, eval_X, hp]

private lemma mem_vanishingIdeal_singleton_eval_iff {K : Type*} [Field K] {σ : Type*}
    (x : σ → K) (p : MvPolynomial σ K) :
    p ∈ vanishingIdeal K {x} ↔ eval x p = 0 := by
  rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval_field]

private noncomputable def truncBelow {K : Type*} [CommRing K] {σ : Type*}
    (k : ℕ) (P : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ m ∈ P.support.filter (fun m ↦ m.degree < k), monomial m (P.coeff m)

private lemma coeff_truncBelow {K : Type*} [CommRing K] {σ : Type*} (k : ℕ)
    (P : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (truncBelow k P).coeff m = if m.degree < k then P.coeff m else 0 := by
  classical
  unfold truncBelow
  rw [coeff_sum]
  by_cases hmk : m.degree < k
  · simp only [hmk, ↓reduceIte]
    by_cases hms : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro s _ hsm
        simp [coeff_monomial, hsm]
      · intro h
        exact (h (Finset.mem_filter.mpr ⟨hms, hmk⟩)).elim
    · rw [notMem_support_iff.mp hms]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hne : s ≠ m := fun heq ↦ hms (heq ▸ (Finset.mem_filter.mp hs).1)
      simp [coeff_monomial, hne]
  · simp only [hmk, ↓reduceIte]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hne : s ≠ m := fun heq ↦ hmk (heq ▸ (Finset.mem_filter.mp hs).2)
    simp [coeff_monomial, hne]

private lemma sub_truncBelow_eq_sum {K : Type*} [CommRing K] {σ : Type*}
    (k : ℕ) (P : MvPolynomial σ K) :
    P - truncBelow k P =
      ∑ m ∈ P.support.filter (fun m ↦ k ≤ m.degree), monomial m (P.coeff m) := by
  classical
  ext m
  rw [coeff_sub, coeff_truncBelow, coeff_sum]
  by_cases hmk : m.degree < k
  · simp only [hmk, ↓reduceIte, sub_self]
    symm
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hne : s ≠ m := fun heq ↦ by
      have := (Finset.mem_filter.mp hs).2
      subst heq
      omega
    simp [coeff_monomial, hne]
  · simp only [hmk, ↓reduceIte, sub_zero]
    by_cases hms : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro s _ hsm
        simp [coeff_monomial, hsm]
      · intro h
        exact (h (Finset.mem_filter.mpr ⟨hms, by omega⟩)).elim
    · rw [notMem_support_iff.mp hms]
      symm
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hne : s ≠ m := fun heq ↦ hms (heq ▸ (Finset.mem_filter.mp hs).1)
      simp [coeff_monomial, hne]

private lemma truncBelow_mem_restrictTotalDegree {K : Type*} [CommRing K] {σ : Type*}
    {k : ℕ} (hk : 1 ≤ k) (P : MvPolynomial σ K) :
    truncBelow k P ∈ restrictTotalDegree σ K (k - 1) := by
  rw [mem_restrictTotalDegree, totalDegree, Finset.sup_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_truncBelow] at hm
  split_ifs at hm with hlt
  · have hdeg : m.sum (fun _ e ↦ e) = m.degree := by
      simp [Finsupp.sum, Finsupp.degree_apply]
    omega
  · exact (hm rfl).elim

private lemma sub_truncBelow_mem_pow_vanishingIdeal_zero {K : Type*} [Field K] {σ : Type*}
    (k : ℕ) (P : MvPolynomial σ K) :
    P - truncBelow k P ∈ (vanishingIdeal K {(0 : σ → K)}) ^ k := by
  classical
  rw [sub_truncBelow_eq_sum]
  refine Ideal.sum_mem _ fun m hm ↦ ?_
  have hkm : k ≤ m.degree := (Finset.mem_filter.mp hm).2
  rw [monomial_eq]
  refine Ideal.mul_mem_left _ _ ?_
  have hprod : m.prod (fun s e ↦ (X s : MvPolynomial σ K) ^ e) ∈
      (vanishingIdeal K {(0 : σ → K)}) ^ m.degree := by
    rw [Finsupp.prod, Finsupp.degree_apply]
    induction m.support using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
      refine Ideal.mul_mem_mul ?_ ih
      exact Ideal.pow_mem_pow (by simp) (m a)
  exact Ideal.pow_le_pow_right hkm hprod

private lemma aeval_sub_truncBelow_mem_pow_ideal {K : Type*} [Field K] {σ : Type*}
    (F : σ → MvPolynomial σ K) (k : ℕ) (P : MvPolynomial σ K) :
    MvPolynomial.aeval (R := K) F (P - truncBelow k P) ∈ (Ideal.span (Set.range F)) ^ k := by
  classical
  have hmem := sub_truncBelow_mem_pow_vanishingIdeal_zero k P
  have hmap : Ideal.map (MvPolynomial.aeval (R := K) F).toRingHom
        (vanishingIdeal K {(0 : σ → K)}) ≤ Ideal.span (Set.range F) := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap]
    change MvPolynomial.aeval (R := K) F p ∈ Ideal.span (Set.range F)
    have hp0 : eval (0 : σ → K) p = 0 := (mem_vanishingIdeal_singleton_eval_iff 0 p).mp hp
    have htr : truncBelow 1 p = 0 := by
      ext m
      rw [coeff_truncBelow]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with hlt
      · have hm0 : m = 0 := by
          rw [Finsupp.degree_apply] at hlt
          ext i
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          have hle : m i ≤ ∑ s ∈ m.support, m s := by
            by_cases hi : i ∈ m.support
            · exact Finset.single_le_sum (fun s _ ↦ Nat.zero_le _) hi
            · simp [Finsupp.notMem_support_iff.mp hi]
          omega
        subst hm0
        rw [← constantCoeff_eq]
        simpa [eval_zero] using hp0
      · rfl
    have hp_sub : p = p - truncBelow 1 p := by rw [htr, sub_zero]
    rw [hp_sub, sub_truncBelow_eq_sum, map_sum]
    refine Ideal.sum_mem _ fun m hm ↦ ?_
    have hdeg1 : 1 ≤ m.degree := (Finset.mem_filter.mp hm).2
    have hsupp_ne : m.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [Finsupp.degree_apply, hempty, Finset.sum_empty] at hdeg1
      omega
    obtain ⟨s₀, hs₀⟩ := hsupp_ne
    have hms₀ : 1 ≤ m s₀ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs₀)
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod, ← Finset.mul_prod_erase _ _ hs₀]
    have hpow : F s₀ ^ m s₀ = F s₀ * F s₀ ^ (m s₀ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hms₀, pow_succ']
    rw [hpow]
    have hmemF : F s₀ ∈ Ideal.span (Set.range F) := Ideal.subset_span ⟨s₀, rfl⟩
    have hrearr :
        C (p.coeff m) * (F s₀ * F s₀ ^ (m s₀ - 1) * ∏ x ∈ m.support.erase s₀, F x ^ m x) =
          (C (p.coeff m) * (F s₀ ^ (m s₀ - 1) * ∏ x ∈ m.support.erase s₀, F x ^ m x)) * F s₀ := by
      ring
    rw [hrearr]
    exact Ideal.mul_mem_left _ _ hmemF
  have hmap_pow :
      Ideal.map (MvPolynomial.aeval (R := K) F).toRingHom ((vanishingIdeal K {(0 : σ → K)}) ^ k) ≤
        (Ideal.span (Set.range F)) ^ k := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hmap k
  exact hmap_pow (Ideal.mem_map_of_mem _ hmem)

private lemma minDegree_mul_ne_zero {K : Type*} [Field K] {σ : Type*}
    {P Q : MvPolynomial σ K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    let mP := P.support.inf' (support_nonempty.mpr hP) Finsupp.degree
    let mQ := Q.support.inf' (support_nonempty.mpr hQ) Finsupp.degree
    ∃ s ∈ (P * Q).support, s.degree = mP + mQ := by
  classical
  intro mP mQ
  let P₀ : MvPolynomial σ K := P.homogeneousComponent mP
  let Q₀ : MvPolynomial σ K := Q.homogeneousComponent mQ
  have hP₀_ne : P₀ ≠ 0 := by
    obtain ⟨a, ha, hda⟩ := Finset.exists_mem_eq_inf' (support_nonempty.mpr hP) Finsupp.degree
    intro h0
    have hc : P₀.coeff a = 0 := by rw [h0]; simp
    have hda' : a.degree = mP := hda.symm
    rw [coeff_homogeneousComponent] at hc
    simp only [hda', ↓reduceIte] at hc
    exact (mem_support_iff.mp ha) hc
  have hQ₀_ne : Q₀ ≠ 0 := by
    obtain ⟨b, hb, hdb⟩ := Finset.exists_mem_eq_inf' (support_nonempty.mpr hQ) Finsupp.degree
    intro h0
    have hc : Q₀.coeff b = 0 := by rw [h0]; simp
    have hdb' : b.degree = mQ := hdb.symm
    rw [coeff_homogeneousComponent] at hc
    simp only [hdb', ↓reduceIte] at hc
    exact (mem_support_iff.mp hb) hc
  have hPQ₀_ne : P₀ * Q₀ ≠ 0 := mul_ne_zero hP₀_ne hQ₀_ne
  obtain ⟨s, hs⟩ := support_nonempty.mpr hPQ₀_ne
  have hs_hom : (P₀ * Q₀).IsHomogeneous (mP + mQ) :=
    (homogeneousComponent_isHomogeneous mP P).mul (homogeneousComponent_isHomogeneous mQ Q)
  have hs_deg : s.degree = mP + mQ := by
    have h := hs_hom (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using h
  have hcoeff_eq : (P * Q).coeff s = (P₀ * Q₀).coeff s := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rcases ab with ⟨a, b⟩
    have hab_sum : a + b = s := Finset.mem_antidiagonal.mp hab
    have hdeg_sum : a.degree + b.degree = mP + mQ := by
      rw [← hs_deg, ← hab_sum, map_add]
    by_cases ha : a ∈ P.support
    · by_cases hb : b ∈ Q.support
      · have ha_ge : mP ≤ a.degree := Finset.inf'_le Finsupp.degree ha
        have hb_ge : mQ ≤ b.degree := Finset.inf'_le Finsupp.degree hb
        have ha_eq : a.degree = mP := by omega
        have hb_eq : b.degree = mQ := by omega
        simp only [P₀, Q₀, coeff_homogeneousComponent, ha_eq, hb_eq, ↓reduceIte]
      · have hQb : Q.coeff b = 0 := notMem_support_iff.mp hb
        simp [P₀, Q₀, coeff_homogeneousComponent, hQb]
    · have hPa : P.coeff a = 0 := notMem_support_iff.mp ha
      simp [P₀, Q₀, coeff_homogeneousComponent, hPa]
  refine ⟨s, ?_, hs_deg⟩
  rw [mem_support_iff, hcoeff_eq]
  exact mem_support_iff.mp hs

private lemma choose_sub_choose_le {R m k : ℕ} (hR : 1 ≤ R) (hmk : m ≤ k) :
    (k + R - 1).choose R - (k - m + R - 1).choose R ≤ m * (k + R - 2).choose (R - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : m ≤ k := by omega
    have hle1 : (k - (m + 1) + R - 1).choose R ≤ (k - m + R - 1).choose R :=
      Nat.choose_le_choose R (by omega)
    have hle2 : (k - m + R - 1).choose R ≤ (k + R - 1).choose R :=
      Nat.choose_le_choose R (by omega)
    have hstep : (k - m + R - 1).choose R - (k - (m + 1) + R - 1).choose R =
        (k - (m + 1) + R - 1).choose (R - 1) := by
      have h1 : k - m + R - 1 = (k - (m + 1) + R - 1) + 1 := by omega
      have h2 : R = (R - 1) + 1 := by omega
      have hpas :
          ((k - (m + 1) + R - 1) + 1).choose ((R - 1) + 1) =
            (k - (m + 1) + R - 1).choose (R - 1) + (k - (m + 1) + R - 1).choose ((R - 1) + 1) :=
        Nat.choose_succ_succ (k - (m + 1) + R - 1) (R - 1)
      rw [← h1, ← h2] at hpas
      omega
    have hstep_le : (k - (m + 1) + R - 1).choose (R - 1) ≤ (k + R - 2).choose (R - 1) :=
      Nat.choose_le_choose (R - 1) (by omega)
    have ih' := ih hm1
    calc
      (k + R - 1).choose R - (k - (m + 1) + R - 1).choose R
          = ((k + R - 1).choose R - (k - m + R - 1).choose R) +
              ((k - m + R - 1).choose R - (k - (m + 1) + R - 1).choose R) := by omega
      _ ≤ m * (k + R - 2).choose (R - 1) + (k + R - 2).choose (R - 1) := by
        rw [hstep]
        omega
      _ = (m + 1) * (k + R - 2).choose (R - 1) := by ring

private lemma coeff_eq_zero_of_mem_pow_vanishingIdeal_zero {K : Type*} [Field K] {σ : Type*}
    {k : ℕ} {p : MvPolynomial σ K}
    (hp : p ∈ (vanishingIdeal K {(0 : σ → K)}) ^ k) {m : σ →₀ ℕ} (hm : m.degree < k) :
    p.coeff m = 0 := by
  classical
  induction k generalizing p m with
  | zero => omega
  | succ k ih =>
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro x hx y hy
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hsum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
      have hdeg : ab.1.degree + ab.2.degree = m.degree := by rw [← hsum, map_add]
      by_cases h2 : ab.2 = 0
      · have hy0 : y.coeff 0 = 0 := by
          have h := (mem_vanishingIdeal_singleton_eval_iff 0 y).mp hy
          rw [← constantCoeff_eq]
          simpa [eval_zero] using h
        rw [h2, hy0, mul_zero]
      · have h2pos : 1 ≤ ab.2.degree := by
          obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr h2
          have hs1 : 1 ≤ ab.2 s := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)
          calc
            1 ≤ ab.2 s := hs1
            _ ≤ ∑ t ∈ ab.2.support, ab.2 t :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hs
            _ = ab.2.degree := rfl
        rw [ih hx (by omega), zero_mul]
    · intro x y hx hy
      simp [hx, hy]

private lemma not_exists_smul_vanishingIdeal_pow_le {K : Type*} [Field K] {R : ℕ} (hR : 1 ≤ R)
    (F : Fin R → MvPolynomial (Fin R) K)
    (hF0 : ∀ i, eval 0 (F i) = 0)
    (hdep : ∃ P : MvPolynomial (Fin R) K, P ≠ 0 ∧ MvPolynomial.aeval (R := K) F P = 0) :
    ¬ ∃ (s : MvPolynomial (Fin R) K) (N : ℕ),
        eval 0 s ≠ 0 ∧ 1 ≤ N ∧
          ∀ p ∈ (vanishingIdeal K {(0 : Fin R → K)}) ^ N, s * p ∈ Ideal.span (Set.range F) := by
  classical
  rintro ⟨s, N, hs0, hN, hsle⟩
  obtain ⟨P, hPne, hPF⟩ := hdep
  let m₀ : Ideal (MvPolynomial (Fin R) K) := vanishingIdeal K {(0 : Fin R → K)}
  let I : Ideal (MvPolynomial (Fin R) K) := Ideal.span (Set.range F)
  have hI_le_m₀ : I ≤ m₀ := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (mem_vanishingIdeal_singleton_eval_iff 0 (F i)).mpr (hF0 i)
  let m : ℕ := P.support.inf' (support_nonempty.mpr hPne) Finsupp.degree
  let q : ℕ := (N - 1 + R).choose R
  let k : ℕ := R * q * (m + 1) + m + 2
  have hk1 : 1 ≤ k := by omega
  let J : Ideal (MvPolynomial (Fin R) K) := I ^ k + m₀ ^ (k * N)
  have hJ_le_m₀k : J ≤ m₀ ^ k := by
    refine sup_le (Ideal.pow_right_mono hI_le_m₀ k) ?_
    exact Ideal.pow_le_pow_right (Nat.le_mul_of_pos_right k hN)
  -- Step A: `s` is invertible modulo `m₀ ^ (k * N)`, hence `m₀ ^ N ≤ I + m₀ ^ (k * N)`.
  have hm₀N_le : m₀ ^ N ≤ I + m₀ ^ (k * N) := by
    let c : K := eval 0 s
    have hc : c ≠ 0 := hs0
    have hc' : constantCoeff s ≠ 0 := by rwa [← eval_zero]
    let h : MvPolynomial (Fin R) K := 1 - C c⁻¹ * s
    have hh_mem : h ∈ m₀ := by
      rw [mem_vanishingIdeal_singleton_eval_iff]
      simp [h, c, inv_mul_cancel₀ hc']
    let u : MvPolynomial (Fin R) K := C c⁻¹ * ∑ r ∈ Finset.range (k * N), h ^ r
    have hus : 1 - u * s = h ^ (k * N) := by
      have h1 : (∑ r ∈ Finset.range (k * N), h ^ r) * (1 - h) = 1 - h ^ (k * N) :=
        geom_sum_mul_neg h (k * N)
      have h1h : 1 - h = C c⁻¹ * s := by simp [h]
      rw [h1h] at h1
      have h2 : u * s = (∑ r ∈ Finset.range (k * N), h ^ r) * (C c⁻¹ * s) := by
        dsimp [u]
        ring
      rw [h2, h1]
      ring
    intro x hx
    have hsplit : x = u * (s * x) + (1 - u * s) * x := by ring
    rw [hsplit]
    refine Submodule.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
    · exact Ideal.mul_mem_left _ u (hsle x hx)
    · rw [hus]
      exact Ideal.mul_mem_right x _ (Ideal.pow_mem_pow hh_mem (k * N))
  -- Step B: Build a surjection from `({e // e.degree ≤ N - 1} → U)` onto `W = K[X] / J`.
  let W := MvPolynomial (Fin R) K ⧸ J
  let mkJ : MvPolynomial (Fin R) K →ₗ[K] W := (Ideal.Quotient.mkₐ K J).toLinearMap
  let V : Submodule K (MvPolynomial (Fin R) K) := restrictTotalDegree (Fin R) K (N - 1)
  let ΦU : restrictTotalDegree (Fin R) K (k - 1) →ₗ[K] W :=
    mkJ.comp ((MvPolynomial.aeval (R := K) F).toLinearMap.comp
      (restrictTotalDegree (Fin R) K (k - 1)).subtype)
  let U : Submodule K W := LinearMap.range ΦU
  let bV := basisRestrictTotalDegree (Fin R) K (N - 1)
  have hfin_eN : Finite {e : Fin R →₀ ℕ // e.degree ≤ N - 1} := by
    refine Finite.of_injective
      (fun e : {e : Fin R →₀ ℕ // e.degree ≤ N - 1} ↦
        (fun i : Fin R ↦ (⟨e.1 i, by
          have hle : e.1 i ≤ e.1.degree := by
            by_cases hi : i ∈ e.1.support
            · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
            · simp [Finsupp.notMem_support_iff.mp hi]
          have := e.2
          omega⟩ : Fin N))) ?_
    intro a b hab
    ext i
    exact congrArg Fin.val (congrFun hab i)
  let _ : Fintype {e : Fin R →₀ ℕ // e.degree ≤ N - 1} := Fintype.ofFinite _
  let spanMap : ({e : Fin R →₀ ℕ // e.degree ≤ N - 1} → U) →ₗ[K] W :=
    { toFun := fun f ↦ ∑ e, Ideal.Quotient.mk J (bV e).1 * (f e).1
      map_add' := fun f g ↦ by
        simp only [Pi.add_apply, Submodule.coe_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a f ↦ by
        simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply, mul_smul_comm,
          Finset.smul_sum] }
  have hspan_surj : Function.Surjective spanMap := by
    have hI_pow_span : ∀ r : ℕ,
        I ^ r = Ideal.span (Set.range fun α : {α : Fin R →₀ ℕ // α.degree = r} ↦
          α.1.prod (fun i d ↦ F i ^ d)) := by
      intro r
      induction r with
      | zero =>
        simp only [pow_zero, Ideal.one_eq_top]
        apply le_antisymm
        · rw [top_le_iff, Ideal.eq_top_iff_one]
          exact Ideal.subset_span ⟨⟨0, by simp⟩, by simp⟩
        · exact le_top
      | succ r ihr =>
        rw [pow_succ, ihr, Ideal.span_mul_span]
        apply le_antisymm <;> rw [Ideal.span_le]
        · rintro _ ⟨_, ⟨⟨α, hα⟩, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
          refine Ideal.subset_span ⟨⟨α + Finsupp.single i 1, ?_⟩, ?_⟩
          · simp [map_add, hα]
          · dsimp only
            rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
              Finsupp.prod_single_index (h := fun i d ↦ F i ^ d) (pow_zero _), pow_one]
        · rintro _ ⟨⟨β, hβ⟩, rfl⟩
          have hne : β.support.Nonempty := by
            by_contra he
            rw [Finset.not_nonempty_iff_eq_empty] at he
            rw [Finsupp.degree_apply, he, Finset.sum_empty] at hβ
            omega
          obtain ⟨i, hi⟩ := hne
          have hbi : 1 ≤ β i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
          let α : Fin R →₀ ℕ := β - Finsupp.single i 1
          have hβα : α + Finsupp.single i 1 = β := by
            ext j
            by_cases hj : j = i
            · subst hj; simp [α]; omega
            · simp [α, Finsupp.single_eq_of_ne hj]
          have hαdeg : α.degree = r := by
            have h := congrArg Finsupp.degree hβα
            simp only [map_add, Finsupp.degree_single, hβ] at h
            omega
          have hprod_eq : β.prod (fun j d ↦ F j ^ d) =
              α.prod (fun j d ↦ F j ^ d) * F i := by
            rw [← hβα,
              Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
              Finsupp.prod_single_index (h := fun j d ↦ F j ^ d) (pow_zero _), pow_one]
          dsimp only
          rw [hprod_eq]
          exact Ideal.subset_span
            ⟨α.prod (fun j d ↦ F j ^ d), ⟨⟨α, hαdeg⟩, rfl⟩, F i, ⟨i, rfl⟩, rfl⟩
    have hind : ∀ r : ℕ, r ≤ k → ∀ p : MvPolynomial (Fin R) K,
        ∃ (f : {e : Fin R →₀ ℕ // e.degree ≤ N - 1} → U)
          (rem : MvPolynomial (Fin R) K),
          rem ∈ I ^ r + m₀ ^ (k * N) ∧ mkJ p = spanMap f + mkJ rem := by
      intro r hr
      induction r with
      | zero =>
        intro p
        refine ⟨0, p, Ideal.mem_sup_left (by simp), by simp⟩
      | succ r ih =>
        intro p
        obtain ⟨f, rem, hrem, hp_eq⟩ := ih (by omega) p
        rw [Ideal.add_eq_sup, Submodule.mem_sup] at hrem
        rcases hrem with ⟨a, ha, b, hb, rfl⟩
        let Fpow : {α : Fin R →₀ ℕ // α.degree = r} → MvPolynomial (Fin R) K :=
          fun α ↦ α.1.prod (fun i d ↦ F i ^ d)
        have hterm : ∀ (α : {α : Fin R →₀ ℕ // α.degree = r}) (c : MvPolynomial (Fin R) K),
            ∃ (g : {e : Fin R →₀ ℕ // e.degree ≤ N - 1} → U)
              (rem' : MvPolynomial (Fin R) K),
              rem' ∈ I ^ (r + 1) + m₀ ^ (k * N) ∧
                mkJ (c * Fpow α) = spanMap g + mkJ rem' := by
          intro α c
          let v : MvPolynomial (Fin R) K := truncBelow N c
          have hvV : v ∈ V := truncBelow_mem_restrictTotalDegree hN c
          have hw_mem : c - v ∈ m₀ ^ N := sub_truncBelow_mem_pow_vanishingIdeal_zero N c
          have hw_split : c - v ∈ I + m₀ ^ (k * N) := hm₀N_le hw_mem
          rw [Ideal.add_eq_sup, Submodule.mem_sup] at hw_split
          rcases hw_split with ⟨wI, hwI, wm, hwm, hcw⟩
          have hFα_mem : Fpow α ∈ I ^ r := by
            rw [hI_pow_span r]
            exact Ideal.subset_span ⟨α, rfl⟩
          have hrem'_mem : (wI + wm) * Fpow α ∈ I ^ (r + 1) + m₀ ^ (k * N) := by
            rw [add_mul wI wm, Ideal.add_eq_sup]
            refine Submodule.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
            · rw [pow_succ']
              exact Ideal.mul_mem_mul hwI hFα_mem
            · exact Ideal.mul_mem_right _ _ hwm
          have hv_repr : v = ∑ e : {e : Fin R →₀ ℕ // e.degree ≤ N - 1},
              C (bV.repr ⟨v, hvV⟩ e) * (bV e).1 := by
            have hrp : (⟨v, hvV⟩ : V) = ∑ e, bV.repr ⟨v, hvV⟩ e • bV e :=
              (bV.sum_repr ⟨v, hvV⟩).symm
            have hval := congrArg Subtype.val hrp
            rw [Submodule.coe_sum] at hval
            exact hval.trans (Finset.sum_congr rfl fun e _ ↦ by simp [smul_eq_C_mul])
          let monα : {e : Fin R →₀ ℕ // e.degree ≤ N - 1} → MvPolynomial (Fin R) K :=
            fun e ↦ monomial α.1 (bV.repr ⟨v, hvV⟩ e)
          have hmonα_k : ∀ e, monα e ∈ restrictTotalDegree (Fin R) K (k - 1) := fun e ↦
            monomial_mem_restrictTotalDegree (by have := α.2; omega) _
          let g : {e : Fin R →₀ ℕ // e.degree ≤ N - 1} → U := fun e ↦
            ⟨mkJ (MvPolynomial.aeval (R := K) F (monα e)), ⟨⟨monα e, hmonα_k e⟩, rfl⟩⟩
          refine ⟨g, (wI + wm) * Fpow α, hrem'_mem, ?_⟩
          have hc_eq : c = v + (wI + wm) := by linear_combination -hcw
          rw [hc_eq, add_mul, map_add]
          congr 1
          rw [hv_repr, Finset.sum_mul, map_sum]
          dsimp only [spanMap, LinearMap.coe_mk, AddHom.coe_mk, g]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          have hmon_ev : MvPolynomial.aeval (R := K) F (monα e) =
              C (bV.repr ⟨v, hvV⟩ e) * Fpow α := by
            rw [aeval_monomial, algebraMap_eq]
          rw [hmon_ev]
          change Ideal.Quotient.mk J (C (bV.repr ⟨v, hvV⟩ e) * (bV e).1 * Fpow α) =
            Ideal.Quotient.mk J (bV e).1 *
              Ideal.Quotient.mk J (C (bV.repr ⟨v, hvV⟩ e) * Fpow α)
          rw [← map_mul]
          congr 1
          ring
        rw [hI_pow_span r, Finsupp.mem_span_range_iff_exists_finsupp] at ha
        obtain ⟨coeffs, hcoeffs⟩ := ha
        choose gα remα hremα heqα using fun α ↦ hterm α (coeffs α)
        refine ⟨f + ∑ α ∈ coeffs.support, gα α, (∑ α ∈ coeffs.support, remα α) + b,
          Submodule.add_mem _ (Ideal.sum_mem _ fun α _ ↦ hremα α) (Ideal.mem_sup_right hb), ?_⟩
        rw [hp_eq, map_add, ← hcoeffs, Finsupp.sum, map_sum, map_add, map_sum, map_add, map_sum]
        have hsum_eq :
            ∑ α ∈ coeffs.support, mkJ (coeffs α • Fpow α) =
              (∑ α ∈ coeffs.support, spanMap (gα α)) + ∑ α ∈ coeffs.support, mkJ (remα α) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simpa [smul_eq_mul] using heqα α
        rw [hsum_eq]
        abel
    intro w
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨f, rem, hrem, hp_eq⟩ := hind k le_rfl p
    have hrem0 : mkJ rem = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hrem
    refine ⟨f, ?_⟩
    simpa [mkJ, hrem0] using hp_eq.symm
  -- Step C: Finite-dimensionality and lower/upper `finrank` bounds on `W` and `U`.
  have hfin_k : Module.Finite K (restrictTotalDegree (Fin R) K (k - 1)) := by
    have hfin_ek : Finite {e : Fin R →₀ ℕ // e.degree ≤ k - 1} := by
      refine Finite.of_injective
        (fun e : {e : Fin R →₀ ℕ // e.degree ≤ k - 1} ↦
          (fun i : Fin R ↦ (⟨e.1 i, by
            have hle : e.1 i ≤ e.1.degree := by
              by_cases hi : i ∈ e.1.support
              · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
              · simp [Finsupp.notMem_support_iff.mp hi]
            have := e.2
            omega⟩ : Fin k))) ?_
      intro a b hab
      ext i
      exact congrArg Fin.val (congrFun hab i)
    exact Module.Finite.of_basis (basisRestrictTotalDegree (Fin R) K (k - 1))
  have _ : Module.Finite K U := Module.Finite.range ΦU
  have _ : Module.Finite K W := Module.Finite.of_surjective spanMap hspan_surj
  -- Lower bound: `restrictTotalDegree (Fin R) K (k - 1)` injects into `W` via `mkJ`.
  have hmkJ_inj :
      Function.Injective (mkJ.comp (restrictTotalDegree (Fin R) K (k - 1)).subtype) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨p, hp⟩ hp0
    have hpm : p ∈ m₀ ^ k := hJ_le_m₀k ((Ideal.Quotient.eq_zero_iff_mem).mp hp0)
    apply Subtype.ext; ext e
    simp only [ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases he : e.degree < k
    · exact coeff_eq_zero_of_mem_pow_vanishingIdeal_zero hpm he
    · exact coeff_eq_zero_of_mem_restrictTotalDegree hp (by omega)
  have hfin_low : (k - 1 + R).choose R ≤ Module.finrank K W := by
    have hle := LinearMap.finrank_le_finrank_of_injective hmkJ_inj
    rw [TauCeti.finrank_restrictTotalDegree] at hle
    simpa using hle
  -- Upper bound on `finrank W` via `spanMap`.
  have hcard_bV : Fintype.card {e : Fin R →₀ ℕ // e.degree ≤ N - 1} = q := by
    have hfin := TauCeti.finrank_restrictTotalDegree (σ := Fin R) (R := K) (N - 1)
    rw [Module.finrank_eq_card_basis bV] at hfin
    simpa [q] using hfin
  have hfin_W_le : Module.finrank K W ≤ q * Module.finrank K U := by
    have hle : Module.finrank K (LinearMap.range spanMap) ≤
        Module.finrank K ({e : Fin R →₀ ℕ // e.degree ≤ N - 1} → U) :=
      LinearMap.finrank_range_le spanMap
    rw [LinearMap.range_eq_top.mpr hspan_surj, finrank_top, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, hcard_bV, smul_eq_mul] at hle
    exact hle
  -- Upper bound on `finrank U` by embedding `restrictTotalDegree (k - m - 1)` into `ker ΦU`.
  let Ψ : restrictTotalDegree (Fin R) K (k - m - 1) →ₗ[K] LinearMap.ker ΦU :=
    { toFun := fun Q ↦
        ⟨⟨truncBelow k (P * Q.1), truncBelow_mem_restrictTotalDegree hk1 (P * Q.1)⟩, by
          rw [LinearMap.mem_ker]
          change Ideal.Quotient.mk J (MvPolynomial.aeval (R := K) F (truncBelow k (P * Q.1))) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          have hsub : MvPolynomial.aeval (R := K) F (truncBelow k (P * Q.1)) =
              -MvPolynomial.aeval (R := K) F (P * Q.1 - truncBelow k (P * Q.1)) := by
            rw [map_sub, map_mul, hPF, zero_mul, zero_sub, neg_neg]
          rw [hsub]
          exact Submodule.neg_mem _ (Ideal.mem_sup_left (aeval_sub_truncBelow_mem_pow_ideal F k _))⟩
      map_add' := fun Q₁ Q₂ ↦ by
        apply Subtype.ext
        apply Subtype.ext
        ext e
        simp only [Submodule.coe_add, mul_add, coeff_truncBelow, AddMonoidAlgebra.coeff_add,
          Finsupp.coe_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c Q ↦ by
        apply Subtype.ext
        apply Subtype.ext
        ext e
        simp only [SetLike.val_smul, RingHom.id_apply, mul_smul_comm, coeff_truncBelow, coeff_smul]
        split_ifs <;> simp }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨Q, hQdeg⟩ hQ0
    by_contra hQne
    have hQne' : Q ≠ 0 := fun h ↦ hQne (Subtype.ext h)
    have htr0 : truncBelow k (P * Q) = 0 := congrArg (fun x ↦ x.1.1) hQ0
    obtain ⟨s, hs, hs_deg⟩ := minDegree_mul_ne_zero hPne hQne'
    have hmQ_le : Q.support.inf' (support_nonempty.mpr hQne') Finsupp.degree ≤ k - m - 1 := by
      obtain ⟨b, hb⟩ := support_nonempty.mpr hQne'
      have h1 : Q.support.inf' (support_nonempty.mpr hQne') Finsupp.degree ≤ b.degree :=
        Finset.inf'_le Finsupp.degree hb
      have h2 : b.degree ≤ Q.totalDegree := by
        have hsup : (b.sum fun _ e ↦ e) ≤ Q.totalDegree :=
          Finset.le_sup (f := fun s : Fin R →₀ ℕ ↦ s.sum fun _ e ↦ e) hb
        simpa [Finsupp.sum, Finsupp.degree_apply] using hsup
      have h3 : Q.totalDegree ≤ k - m - 1 := (mem_restrictTotalDegree _ _ _).mp hQdeg
      omega
    have hs_lt : s.degree < k := by omega
    have hcs : (truncBelow k (P * Q)).coeff s = (P * Q).coeff s := by
      rw [coeff_truncBelow]
      simp only [hs_lt, ↓reduceIte]
    rw [htr0] at hcs
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcs
    exact (mem_support_iff.mp hs) hcs.symm
  have hker_ge : (k - m - 1 + R).choose R ≤ Module.finrank K (LinearMap.ker ΦU) := by
    have hle := LinearMap.finrank_le_finrank_of_injective hΨ_inj
    rw [TauCeti.finrank_restrictTotalDegree] at hle
    simpa using hle
  have hrank_null : Module.finrank K U + Module.finrank K (LinearMap.ker ΦU) =
      (k - 1 + R).choose R := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ΦU
    rw [TauCeti.finrank_restrictTotalDegree] at hrn
    simpa [U] using hrn
  have hfin_U_le : Module.finrank K U ≤ m * (k + R - 2).choose (R - 1) := by
    have h1 : k - 1 + R = k + R - 1 := by omega
    have h2 : k - m - 1 + R = k - m + R - 1 := by omega
    rw [h1] at hrank_null
    rw [h2] at hker_ge
    have hsub := choose_sub_choose_le hR (by omega : m ≤ k)
    omega
  -- Final arithmetic contradiction.
  have hcomb : (k + R - 1).choose R ≤ q * (m * (k + R - 2).choose (R - 1)) := by
    have h1 : k - 1 + R = k + R - 1 := by omega
    calc
      (k + R - 1).choose R = (k - 1 + R).choose R := by rw [h1]
      _ ≤ Module.finrank K W := hfin_low
      _ ≤ q * Module.finrank K U := hfin_W_le
      _ ≤ q * (m * (k + R - 2).choose (R - 1)) := Nat.mul_le_mul_left q hfin_U_le
  have hident : (k + R - 1) * (k + R - 2).choose (R - 1) = (k + R - 1).choose R * R := by
    have h0 := Nat.add_one_mul_choose_eq (k + R - 2) (R - 1)
    have h1 : k + R - 2 + 1 = k + R - 1 := by omega
    have h2 : R - 1 + 1 = R := by omega
    rwa [h1, h2] at h0
  have hpos : 0 < (k + R - 2).choose (R - 1) := Nat.choose_pos (by omega)
  have hmul_le : (k + R - 1) * (k + R - 2).choose (R - 1) ≤
      (R * q * m) * (k + R - 2).choose (R - 1) := by
    rw [hident]
    calc
      (k + R - 1).choose R * R ≤ q * (m * (k + R - 2).choose (R - 1)) * R :=
        Nat.mul_le_mul_right R hcomb
      _ = (R * q * m) * (k + R - 2).choose (R - 1) := by ring
  have hk_le : k + R - 1 ≤ R * q * m := Nat.le_of_mul_le_mul_right hmul_le hpos
  have : R * q * (m + 1) = R * q * m + R * q := by ring
  omega

/-- If `F : Fin R → MvPolynomial (Fin R) K` (`R ≥ 1`) vanishes at `0` and its components are
algebraically dependent (`¬ Function.Injective (aeval F)`), then there exists a prime ideal `P`
containing `Ideal.span (Set.range F)` and strictly contained in `vanishingIdeal K {0}`. -/
theorem exists_prime_lt_vanishingIdeal_zero_of_not_injective {K : Type*} [Field K] {R : ℕ}
    (hR : 1 ≤ R) (F : Fin R → MvPolynomial (Fin R) K)
    (hF0 : ∀ i, eval 0 (F i) = 0)
    (hdep : ¬ Function.Injective (MvPolynomial.aeval (R := K) F)) :
    ∃ P : Ideal (MvPolynomial (Fin R) K),
      P.IsPrime ∧ Ideal.span (Set.range F) ≤ P ∧ P < vanishingIdeal K {(0 : Fin R → K)} := by
  classical
  have hexP : ∃ P : MvPolynomial (Fin R) K, P ≠ 0 ∧ MvPolynomial.aeval (R := K) F P = 0 := by
    by_contra hall
    push Not at hall
    apply hdep
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    exact hall p hp0 hp
  let m₀ : Ideal (MvPolynomial (Fin R) K) := vanishingIdeal K {(0 : Fin R → K)}
  let I : Ideal (MvPolynomial (Fin R) K) := Ideal.span (Set.range F)
  have hm₀_max : m₀.IsMaximal := by
    have hker : RingHom.ker (eval (0 : Fin R → K)) = m₀ := by
      ext p
      simp [m₀]
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨C c, eval_C c⟩
  have _ : m₀.IsPrime := hm₀_max.isPrime
  by_contra hno
  push Not at hno
  have hall_eq : ∀ P : Ideal (MvPolynomial (Fin R) K), P.IsPrime → I ≤ P → P ≤ m₀ → P = m₀ := by
    intro P hP hIP hPm
    by_contra hne
    exact hno P hP hIP (lt_of_le_of_ne hPm hne)
  -- Localize at `m₀` and show `Ideal.map f m₀ ≤ (Ideal.map f I).radical`.
  let S := Localization.AtPrime m₀
  let f : MvPolynomial (Fin R) K →+* S := algebraMap (MvPolynomial (Fin R) K) S
  have hm₀_le_rad : Ideal.map f m₀ ≤ (Ideal.map f I).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun Q ⟨hIQ, hQprime⟩ ↦ ?_
    let P := Q.comap f
    have hPprime : P.IsPrime := hQprime.comap f
    have hIP : I ≤ P := Ideal.map_le_iff_le_comap.mp hIQ
    have hPm : P ≤ m₀ := by
      intro x hx
      by_contra hxm
      have hu : IsUnit (f x) := IsLocalization.map_units S (⟨x, hxm⟩ : m₀.primeCompl)
      exact hQprime.ne_top (Ideal.eq_top_of_isUnit_mem Q hx hu)
    have hPeq : P = m₀ := hall_eq P hPprime hIP hPm
    rw [Ideal.map_le_iff_le_comap]
    exact hPeq.symm.le
  have hX_rad : ∀ i : Fin R, ∃ (s_i : MvPolynomial (Fin R) K) (n_i : ℕ),
      eval 0 s_i ≠ 0 ∧ s_i * X i ^ n_i ∈ I := fun i ↦ by
    have hXi_mem : f (X i) ∈ (Ideal.map f I).radical :=
      hm₀_le_rad (Ideal.mem_map_of_mem f (by simp [m₀]))
    obtain ⟨n_i, hn_i⟩ := hXi_mem
    rw [← map_pow] at hn_i
    obtain ⟨⟨⟨a, haI⟩, s_i⟩, hs_eq⟩ :=
      (IsLocalization.mem_map_algebraMap_iff m₀.primeCompl S).mp hn_i
    have hs_eq' : algebraMap (MvPolynomial (Fin R) K) S (X i ^ n_i * s_i.1) =
        algebraMap (MvPolynomial (Fin R) K) S a := by
      simpa only [map_mul] using hs_eq
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists m₀.primeCompl S).mp hs_eq'
    refine ⟨(t : MvPolynomial (Fin R) K) * (s_i : MvPolynomial (Fin R) K), n_i, ?_, ?_⟩
    · have ht0 : eval 0 (t : MvPolynomial (Fin R) K) ≠ 0 := fun h0 ↦
        t.2 ((mem_vanishingIdeal_singleton_eval_iff 0 _).mpr h0)
      have hs0 : eval 0 (s_i : MvPolynomial (Fin R) K) ≠ 0 := fun h0 ↦
        s_i.2 ((mem_vanishingIdeal_singleton_eval_iff 0 _).mpr h0)
      rw [map_mul]
      exact mul_ne_zero ht0 hs0
    · have hmul : (t : MvPolynomial (Fin R) K) * (s_i : MvPolynomial (Fin R) K) * X i ^ n_i =
          (t : MvPolynomial (Fin R) K) * a := by
        linear_combination ht
      rw [hmul]
      exact Ideal.mul_mem_left I _ haI
  choose s_i n_i hs_i hsi_mem using hX_rad
  let s : MvPolynomial (Fin R) K := ∏ i : Fin R, s_i i
  let N : ℕ := 1 + ∑ i : Fin R, n_i i
  refine not_exists_smul_vanishingIdeal_pow_le hR F hF0 hexP ⟨s, N, ?_, by omega, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hs_i i
  · intro p hp
    rw [p.as_sum, Finset.mul_sum]
    refine Ideal.sum_mem I fun e he ↦ ?_
    have he_ge : N ≤ e.degree := by
      by_contra hlt
      exact (mem_support_iff.mp he) (coeff_eq_zero_of_mem_pow_vanishingIdeal_zero hp (by omega))
    have hex_i : ∃ i : Fin R, n_i i ≤ e i := by
      by_contra hall
      push Not at hall
      have hsum_le : ∑ i : Fin R, e i ≤ ∑ i : Fin R, n_i i :=
        Finset.sum_le_sum fun i _ ↦ le_of_lt (hall i)
      have he_eq : e.degree = ∑ i : Fin R, e i := Finsupp.degree_eq_sum e
      omega
    obtain ⟨i₀, hi₀⟩ := hex_i
    rw [monomial_eq, Finsupp.prod]
    have hsi₀_dvd : s_i i₀ ∣ s := Finset.dvd_prod_of_mem s_i (Finset.mem_univ i₀)
    obtain ⟨s_rest, hs_rest⟩ := hsi₀_dvd
    have hpow_dvd : X i₀ ^ n_i i₀ ∣ ∏ i ∈ e.support, (X i : MvPolynomial (Fin R) K) ^ e i := by
      by_cases hi₀s : i₀ ∈ e.support
      · rw [← Finset.mul_prod_erase _ _ hi₀s]
        exact dvd_mul_of_dvd_left (pow_dvd_pow (X i₀) hi₀) _
      · have he0 : e i₀ = 0 := Finsupp.notMem_support_iff.mp hi₀s
        have hn0 : n_i i₀ = 0 := by omega
        rw [hn0, pow_zero]
        exact one_dvd _
    obtain ⟨q_rest, hq_rest⟩ := hpow_dvd
    have hrearr : s * (C (p.coeff e) * ∏ i ∈ e.support, X i ^ e i) =
        (C (p.coeff e) * s_rest * q_rest) * (s_i i₀ * X i₀ ^ n_i i₀) := by
      rw [hs_rest, hq_rest]
      ring
    rw [hrearr]
    exact Ideal.mul_mem_left I _ (hsi_mem i₀)

end AlgebraicDependenceAtZero

/-! ### 2. Euclidean non-isolation of positive-dimensional complex varieties -/

section EuclideanNonIsolation

private lemma continuous_eval_mvPoly {σ : Type*} (p : MvPolynomial σ ℂ) :
    Continuous (fun x : σ → ℂ ↦ eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : (fun x : σ → ℂ ↦ eval x (C a)) = fun _ ↦ a := funext fun _ ↦ eval_C a
    rw [this]
    exact continuous_const
  | add p q hp hq =>
    have : (fun x : σ → ℂ ↦ eval x (p + q)) = fun x ↦ eval x p + eval x q :=
      funext fun x ↦ map_add _ _ _
    rw [this]
    exact hp.add hq
  | mul_X p i hp =>
    have : (fun x : σ → ℂ ↦ eval x (p * X i)) = fun x ↦ eval x p * x i :=
      funext fun x ↦ by rw [map_mul, eval_X]
    rw [this]
    exact hp.mul (continuous_apply i)

private lemma cauchy_root_bound (p : Polynomial ℂ) (hp : p.Monic) {z : ℂ} (hz : p.eval z = 0) :
    ‖z‖ ≤ max 1 (∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖) := by
  by_cases hz1 : ‖z‖ ≤ 1
  · exact hz1.trans (le_max_left _ _)
  · push Not at hz1
    have hd_pos : 0 < p.natDegree := by
      by_contra h0
      have hd0 : p.natDegree = 0 := by omega
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp hd0
      rw [hp1, Polynomial.eval_one] at hz
      exact one_ne_zero hz
    have hlead : z ^ p.natDegree = -(∑ k ∈ Finset.range p.natDegree, p.coeff k * z ^ k) := by
      have hev := p.eval_eq_sum_range z
      rw [Finset.sum_range_succ, ← Polynomial.leadingCoeff, hp.leadingCoeff, one_mul] at hev
      rw [hz] at hev
      linear_combination -hev
    have hnorm : ‖z‖ ^ p.natDegree ≤
        (∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖) * ‖z‖ ^ (p.natDegree - 1) := by
      calc
        ‖z‖ ^ p.natDegree = ‖z ^ p.natDegree‖ := (norm_pow z _).symm
        _ = ‖-(∑ k ∈ Finset.range p.natDegree, p.coeff k * z ^ k)‖ := by rw [hlead]
        _ = ‖∑ k ∈ Finset.range p.natDegree, p.coeff k * z ^ k‖ := norm_neg _
        _ ≤ ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * ‖z‖ ^ (p.natDegree - 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [norm_mul, norm_pow]
          have hkl : k ≤ p.natDegree - 1 := by
            have := Finset.mem_range.mp hk
            omega
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (le_of_lt hz1) hkl) (norm_nonneg _)
        _ = (∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖) * ‖z‖ ^ (p.natDegree - 1) :=
          (Finset.sum_mul _ _ _).symm
    have hpow_eq : ‖z‖ ^ p.natDegree = ‖z‖ * ‖z‖ ^ (p.natDegree - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ']
    rw [hpow_eq] at hnorm
    have hpos : 0 < ‖z‖ ^ (p.natDegree - 1) := pow_pos (by linarith) _
    exact (le_of_mul_le_mul_right hnorm hpos).trans (le_max_right _ _)

private lemma eval_aeval_shift {R : ℕ} (a x : Fin R → ℂ) (p : MvPolynomial (Fin R) ℂ) :
    eval x (MvPolynomial.aeval (R := ℂ) (fun i ↦ X i + C (a i)) p) = eval (x + a) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, map_mul, eval_X, map_add, eval_X, eval_C, hp]
    rfl

private noncomputable def shiftEquiv {R : ℕ} (a : Fin R → ℂ) :
    MvPolynomial (Fin R) ℂ ≃ₐ[ℂ] MvPolynomial (Fin R) ℂ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (R := ℂ) fun i ↦ X i + C (a i))
    (MvPolynomial.aeval (R := ℂ) fun i ↦ X i - C (a i))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_sub, aeval_C, algebraMap_eq]
      ring)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_add, aeval_C, algebraMap_eq]
      ring)

private lemma eval_shiftEquiv {R : ℕ} (a x : Fin R → ℂ) (p : MvPolynomial (Fin R) ℂ) :
    eval x (shiftEquiv a p) = eval (x + a) p :=
  eval_aeval_shift a x p

private lemma eval_shiftEquiv_symm {R : ℕ} (a x : Fin R → ℂ) (p : MvPolynomial (Fin R) ℂ) :
    eval x ((shiftEquiv a).symm p) = eval (x - a) p := by
  have h := eval_aeval_shift (-a) x p
  have hfun : (fun i : Fin R ↦ (X i : MvPolynomial (Fin R) ℂ) + C ((-a) i)) =
      fun i ↦ X i - C (a i) := by
    ext i
    simp [sub_eq_add_neg]
  rw [hfun] at h
  simpa [shiftEquiv, sub_eq_add_neg] using h

private lemma exists_mem_ball_ne_zeroLocus_of_prime_lt_zero {R : ℕ}
    (P : Ideal (MvPolynomial (Fin R) ℂ)) (hP : P.IsPrime)
    (hP_lt : P < vanishingIdeal ℂ {(0 : Fin R → ℂ)}) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin R → ℂ, x ∈ zeroLocus ℂ P ∧ x ≠ 0 ∧ dist x 0 < ε := by
  classical
  let A := MvPolynomial (Fin R) ℂ ⧸ P
  have _ : P.IsPrime := hP
  have _ : IsDomain A := Ideal.Quotient.isDomain P
  obtain ⟨s, hs_le, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_quotient P hP.ne_top
  -- First show `1 ≤ s`: otherwise `A` is a field and `P` is maximal, contradicting `P < m₀`.
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    subst hs_eq
    let _ : Algebra (MvPolynomial (Fin 0) ℂ) A := g.toRingHom.toAlgebra
    have _ : Algebra.IsIntegral (MvPolynomial (Fin 0) ℂ) A := ⟨hg_int⟩
    have hF0 : IsField (MvPolynomial (Fin 0) ℂ) :=
      (isEmptyAlgEquiv ℂ (Fin 0)).toRingEquiv.toMulEquiv.isField (Field.toIsField ℂ)
    have hFA : IsField A := isField_of_isIntegral_of_isField' hF0
    have hPmax : P.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mpr hFA
    have hm₀_ne_top : vanishingIdeal ℂ {(0 : Fin R → ℂ)} ≠ ⊤ := by
      intro htop
      have h1 : (1 : MvPolynomial (Fin R) ℂ) ∈ vanishingIdeal ℂ {(0 : Fin R → ℂ)} := by
        rw [htop]; trivial
      have h10 := (mem_vanishingIdeal_singleton_eval_iff 0 (1 : MvPolynomial (Fin R) ℂ)).mp h1
      simp at h10
    exact (ne_of_lt hP_lt) (hPmax.eq_of_le hm₀_ne_top (le_of_lt hP_lt))
  -- Lift `g (X l)` and translate so that the lifted polynomials `y l` vanish at `0`.
  have hlift : ∀ l : Fin s, ∃ p : MvPolynomial (Fin R) ℂ, Ideal.Quotient.mk P p = g (X l) :=
    fun l ↦ Ideal.Quotient.mk_surjective (g (X l))
  choose y₀ hy₀ using hlift
  let c : Fin s → ℂ := fun l ↦ eval 0 (y₀ l)
  let y : Fin s → MvPolynomial (Fin R) ℂ := fun l ↦ y₀ l - C (c l)
  have hy0 : ∀ l : Fin s, eval 0 (y l) = 0 := fun l ↦ by simp [y, c]
  let σ : MvPolynomial (Fin s) ℂ ≃ₐ[ℂ] MvPolynomial (Fin s) ℂ := (shiftEquiv c).symm
  let g₀ : MvPolynomial (Fin s) ℂ →ₐ[ℂ] A := g.comp σ.toAlgHom
  have hg₀_inj : Function.Injective g₀ := hg_inj.comp σ.injective
  have hg₀_int : g₀.IsIntegral := by
    intro a
    obtain ⟨p, hp_monic, hp_eval⟩ := hg_int a
    refine ⟨p.map σ.symm.toRingHom, hp_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : g₀.toRingHom.comp σ.symm.toRingHom = g.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change g₀ (σ.symm (C r)) = g (C r)
        simp [g₀]
      · intro l
        change g₀ (σ.symm (X l)) = g (X l)
        simp [g₀]
    rw [hcomp]
    exact hp_eval
  have hg₀_eq : ∀ q : MvPolynomial (Fin s) ℂ,
      g₀ q = Ideal.Quotient.mk P (MvPolynomial.aeval (R := ℂ) y q) := by
    have h1 : g₀ = (Ideal.Quotient.mkₐ ℂ P).comp (MvPolynomial.aeval (R := ℂ) y) := by
      apply MvPolynomial.algHom_ext; intro l
      change g ((shiftEquiv c).symm (X l)) =
        Ideal.Quotient.mk P (MvPolynomial.aeval (R := ℂ) y (X l))
      simp only [shiftEquiv, AlgEquiv.ofAlgHom_symm_apply, aeval_X, map_sub, y, ← hy₀ l]
      congr 1; rw [← algebraMap_eq, AlgHom.commutes]; rfl
    intro q
    exact congrArg (fun f : MvPolynomial (Fin s) ℂ →ₐ[ℂ] A ↦ f q) h1
  -- Helper: evaluating elements of `A` at any `x ∈ zeroLocus ℂ P`.
  have heval_g₀ : ∀ (x : Fin R → ℂ), x ∈ zeroLocus ℂ P →
      ∀ (q : Polynomial (MvPolynomial (Fin s) ℂ)) (p : MvPolynomial (Fin R) ℂ),
        q.eval₂ g₀.toRingHom (Ideal.Quotient.mk P p) = 0 →
        (q.map (eval (fun l ↦ eval x (y l)))).eval (eval x p) = 0 := by
    intro x hx q p hqp
    let evA : A →+* ℂ := Ideal.Quotient.lift P (eval x) fun r hr ↦ by
      have h := hx r hr
      rwa [aeval_eq_eval_field] at h
    have hevA_g₀ : evA.comp g₀.toRingHom = eval (fun l ↦ eval x (y l)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hg₀_eq, aeval_C,
          algebraMap_eq, eval_C, evA]
        rw [Ideal.Quotient.lift_mk, eval_C]
      · intro l
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hg₀_eq, aeval_X,
          eval_X, evA]
        rw [Ideal.Quotient.lift_mk]
    have h0 := congrArg evA hqp
    rw [map_zero, Polynomial.hom_eval₂, hevA_g₀] at h0
    have hev_p : evA (Ideal.Quotient.mk P p) = eval x p := Ideal.Quotient.lift_mk P _ _
    rw [hev_p, ← Polynomial.eval_map] at h0
    exact h0
  -- Monic integral equations for each coordinate `X i` over `MvPolynomial (Fin s) ℂ`.
  have hM : ∀ i : Fin R, ∃ M : Polynomial (MvPolynomial (Fin s) ℂ), M.Monic ∧
      M.eval₂ g₀.toRingHom (Ideal.Quotient.mk P (X i)) = 0 :=
    fun i ↦ hg₀_int (Ideal.Quotient.mk P (X i))
  choose M hM_monic hM_eval using hM
  -- The zero fiber `Z₀ = V(P) ∩ y⁻¹(0)` is finite.
  let Z₀ : Set (Fin R → ℂ) := {b | b ∈ zeroLocus ℂ P ∧ ∀ l, eval b (y l) = 0}
  have hZ₀_fin : Z₀.Finite := by
    refine (Set.Finite.pi fun i : Fin R ↦
      ((M i).map (eval (0 : Fin s → ℂ))).roots.toFinset.finite_toSet).subset ?_
    intro b hb i _
    have hroot : ((M i).map (eval (0 : Fin s → ℂ))).eval (b i) = 0 := by
      have h := heval_g₀ b hb.1 (M i) (X i) (hM_eval i)
      have hfun : (fun l ↦ eval b (y l)) = (0 : Fin s → ℂ) := funext hb.2
      simpa [hfun] using h
    have hne0 : (M i).map (eval (0 : Fin s → ℂ)) ≠ 0 := (hM_monic i).map _ |>.ne_zero
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne0).mpr hroot)
  -- Uniform Cauchy bound for points in `V(P)` with `‖y(x)‖ ≤ 1`.
  have hbound : ∃ Cbd : ℝ, ∀ x : Fin R → ℂ, x ∈ zeroLocus ℂ P →
      (∀ l, ‖eval x (y l)‖ ≤ 1) → ‖x‖ ≤ Cbd := by
    have hcoeff_bd : ∀ (i : Fin R) (k : ℕ), ∃ B_ik : ℝ,
        ∀ t : Fin s → ℂ, (∀ l, ‖t l‖ ≤ 1) → ‖eval t ((M i).coeff k)‖ ≤ B_ik := fun i k ↦ by
      have hcomp : IsCompact (Metric.closedBall (0 : Fin s → ℂ) 1) := isCompact_closedBall 0 1
      have hcont : ContinuousOn (fun t : Fin s → ℂ ↦ ‖eval t ((M i).coeff k)‖)
          (Metric.closedBall 0 1) := (continuous_eval_mvPoly _).norm.continuousOn
      obtain ⟨B_ik, hB⟩ := hcomp.exists_bound_of_continuousOn hcont
      refine ⟨B_ik, fun t ht ↦ ?_⟩
      have ht_mem : t ∈ Metric.closedBall (0 : Fin s → ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        exact ht
      have h := hB t ht_mem
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at h
    choose B_ik hB_ik using hcoeff_bd
    let C' : ℝ := max 1 (∑ i : Fin R, ∑ k ∈ Finset.range (M i).natDegree, max 0 (B_ik i k))
    refine ⟨C', fun x hx hxy ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
    intro i
    let p_x := (M i).map (eval (fun l ↦ eval x (y l)))
    have hp_monic : p_x.Monic := (hM_monic i).map _
    have hp_root : p_x.eval (x i) = 0 := by
      simpa [p_x] using heval_g₀ x hx (M i) (X i) (hM_eval i)
    have hdeg_eq : p_x.natDegree = (M i).natDegree := (hM_monic i).natDegree_map _
    have hcb := cauchy_root_bound p_x hp_monic hp_root
    refine hcb.trans (max_le (le_max_left _ _) ?_)
    refine le_trans ?_ (le_max_right _ _)
    rw [hdeg_eq]
    refine le_trans ?_
      (Finset.single_le_sum (f := fun j : Fin R ↦
        ∑ k ∈ Finset.range (M j).natDegree, max 0 (B_ik j k))
        (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ le_max_left _ _) (Finset.mem_univ i))
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Polynomial.coeff_map]
    exact (hB_ik i k (fun l ↦ eval x (y l)) hxy).trans (le_max_right _ _)
  obtain ⟨Cbd, hC⟩ := hbound
  -- Separating polynomial `h` vanishing at `0` and taking value `1` on `Z₀ \ {0}`.
  let S₀ : Finset (Fin R → ℂ) := hZ₀_fin.toFinset.erase 0
  have hcoord : ∀ b : Fin R → ℂ, b ≠ 0 → ∃ j : Fin R, b j ≠ 0 := by
    intro b hb
    by_contra hall
    push Not at hall
    exact hb (funext hall)
  let h : MvPolynomial (Fin R) ℂ :=
    1 - ∏ b ∈ S₀,
      if hb : b ≠ 0 then 1 - C (b (hcoord b hb).choose)⁻¹ * X (hcoord b hb).choose else 1
  have hh0 : eval 0 h = 0 := by
    have hprod1 :
        (∏ b ∈ S₀,
          eval 0 (if hb : b ≠ 0 then
            1 - C (b (hcoord b hb).choose)⁻¹ * X (hcoord b hb).choose else 1)) = 1 := by
      refine Finset.prod_eq_one fun b _ ↦ ?_
      split_ifs <;> simp
    rw [show eval 0 h = 1 - ∏ b ∈ S₀, eval 0 (if hb : b ≠ 0 then
      1 - C (b (hcoord b hb).choose)⁻¹ * X (hcoord b hb).choose else 1) by
        simp only [h, map_sub, map_one, map_prod], hprod1, sub_self]
  have hh_sep : ∀ b ∈ Z₀, b ≠ 0 → eval b h = 1 := by
    intro b hb hb0
    have hbS : b ∈ S₀ := Finset.mem_erase.mpr ⟨hb0, hZ₀_fin.mem_toFinset.mpr hb⟩
    have hfac0 :
        eval b (if hb' : b ≠ 0 then
          1 - C (b (hcoord b hb').choose)⁻¹ * X (hcoord b hb').choose else 1) = 0 := by
      split_ifs
      simp [inv_mul_cancel₀ (hcoord b hb0).choose_spec]
    have hprod0 :
        (∏ b' ∈ S₀,
          eval b (if hb' : b' ≠ 0 then
            1 - C (b' (hcoord b' hb').choose)⁻¹ * X (hcoord b' hb').choose else 1)) = 0 :=
      Finset.prod_eq_zero hbS hfac0
    rw [show eval b h = 1 - ∏ b' ∈ S₀, eval b (if hb' : b' ≠ 0 then
      1 - C (b' (hcoord b' hb').choose)⁻¹ * X (hcoord b' hb').choose else 1) by
        simp only [h, map_sub, map_one, map_prod], hprod0, sub_zero]
  -- Minimal polynomial `Q` of `mk P h` over the UFD (hence integrally closed) ring `ℂ[Y]`.
  let _ : Algebra (MvPolynomial (Fin s) ℂ) A := g₀.toRingHom.toAlgebra
  have _ : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) A := ⟨hg₀_int⟩
  have _ : FaithfulSMul (MvPolynomial (Fin s) ℂ) A :=
    (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin s) ℂ) A).mpr hg₀_inj
  have _ : Module.IsTorsionFree (MvPolynomial (Fin s) ℂ) A := by
    refine ⟨fun {b} hb ↦ ?_⟩
    intro a₁ a₂ ha
    change g₀ b * a₁ = g₀ b * a₂ at ha
    have hgb : g₀ b ≠ 0 := fun h0 ↦ hb.ne_zero (hg₀_inj (h0.trans (map_zero g₀).symm))
    exact mul_left_cancel₀ hgb ha
  have _ : IsIntegrallyClosed (MvPolynomial (Fin s) ℂ) :=
    (Polynomial.isIntegrallyClosed_iff' (K := FractionRing (MvPolynomial (Fin s) ℂ))).mpr
      fun p hp ↦ hp.isPrimitive.irreducible_iff_irreducible_map_fraction_map
  have hh_int : IsIntegral (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk P h) :=
    hg₀_int (Ideal.Quotient.mk P h)
  let Q : Polynomial (MvPolynomial (Fin s) ℂ) :=
    minpoly (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk P h)
  have hQ_monic : Q.Monic := minpoly.monic hh_int
  have hQ_eval : Polynomial.aeval (Ideal.Quotient.mk P h) Q = 0 :=
    minpoly.aeval (MvPolynomial (Fin s) ℂ) _
  have hQ_ker :
      RingHom.ker ((Polynomial.aeval (Ideal.Quotient.mk P h)).toRingHom :
          Polynomial (MvPolynomial (Fin s) ℂ) →+* A) = Ideal.span {Q} :=
    minpoly.ker_eval hh_int
  have h0_mem : (0 : Fin R → ℂ) ∈ zeroLocus ℂ P := by
    intro p hp
    exact (mem_vanishingIdeal_singleton_iff 0 p).mp (le_of_lt hP_lt hp)
  let Q₀ : Polynomial ℂ := Q.map (eval (0 : Fin s → ℂ))
  have hQ₀_monic : Q₀.Monic := hQ_monic.map _
  have hQ₀_root0 : Q₀.eval 0 = 0 := by
    have hQ_eval' : Q.eval₂ g₀.toRingHom (Ideal.Quotient.mk P h) = 0 := by
      simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hQ_eval
    have h1 := heval_g₀ 0 h0_mem Q h hQ_eval'
    have hfun : (fun l ↦ eval 0 (y l)) = (0 : Fin s → ℂ) := funext hy0
    rw [hfun, hh0] at h1
    exact h1
  -- Perturb `t_n = (1/(n+1), 0, ..., 0)` and apply continuity of roots to `Q(t_n, T)`.
  let t : ℕ → (Fin s → ℂ) := fun n l ↦ if l.val = 0 then ((n : ℂ) + 1)⁻¹ else 0
  have ht_norm : ∀ n l, ‖t n l‖ ≤ 1 := fun n l ↦ by
    dsimp [t]
    split_ifs
    · rw [norm_inv]
      have hge : (1 : ℝ) ≤ ‖(n : ℂ) + 1‖ := by
        have hcast : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      exact inv_le_one_of_one_le₀ hge
    · simp
  have ht_tendsto : Filter.Tendsto t Filter.atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro l
    dsimp [t]
    split_ifs
    · have hreal : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp
      have hcplx :
          Filter.Tendsto (Complex.ofReal ∘ fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) := by
        simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      refine hcplx.congr fun n ↦ ?_
      change Complex.ofReal ((n : ℝ) + 1)⁻¹ = ((n : ℂ) + 1)⁻¹
      push_cast
      rfl
    · exact tendsto_const_nhds
  have hroots_seq : ∀ m : ℕ, ∃ (n : ℕ) (w : ℂ), m ≤ n ∧
      (Q.map (eval (t n))).eval w = 0 ∧ ‖w‖ < ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    have hεm : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨δ, hδ, hcont_roots⟩ := hQ₀_monic.exists_prod_X_sub_C_norm_sub_lt hεm
    have hev_coeff : ∀ i : Fin Q₀.natDegree,
        ∀ᶠ n in Filter.atTop, ‖(Q.map (eval (t n))).coeff i - Q₀.coeff i‖ < δ := fun i ↦ by
      have htend : Filter.Tendsto (fun n ↦ eval (t n) (Q.coeff i)) Filter.atTop
          (𝓝 (eval 0 (Q.coeff i))) :=
        (continuous_eval_mvPoly (Q.coeff i)).continuousAt.tendsto.comp ht_tendsto
      have hdist := (Metric.tendsto_nhds.mp htend) δ hδ
      exact hdist.mono fun n hn ↦ by
        simpa [Q₀, Polynomial.coeff_map, dist_eq_norm] using hn
    have hev_all : ∀ᶠ n in Filter.atTop,
        m ≤ n ∧ ∀ i < Q₀.natDegree, ‖(Q.map (eval (t n))).coeff i - Q₀.coeff i‖ < δ := by
      have hfin_ev : ∀ᶠ n in Filter.atTop,
          ∀ i : Fin Q₀.natDegree, ‖(Q.map (eval (t n))).coeff i - Q₀.coeff i‖ < δ :=
        Filter.eventually_all.mpr hev_coeff
      exact (Filter.eventually_ge_atTop m).and hfin_ev |>.mono fun n ⟨hmn, hi⟩ ↦
        ⟨hmn, fun i hilt ↦ hi ⟨i, hilt⟩⟩
    obtain ⟨n, hmn, hclose⟩ := hev_all.exists
    have hQn_monic : (Q.map (eval (t n))).Monic := hQ_monic.map _
    have hQn_deg : (Q.map (eval (t n))).natDegree = Q₀.natDegree := by
      rw [hQ_monic.natDegree_map, hQ_monic.natDegree_map]
    obtain ⟨a, b, hQ₀_prod, hQn_prod, hab⟩ := hcont_roots _ hQn_monic hQn_deg hclose
    have hprod0 : (∏ i : Fin Q₀.natDegree, (0 - a i)) = 0 := by
      have h := congrArg (Polynomial.eval (0 : ℂ)) hQ₀_prod
      rw [hQ₀_root0, Polynomial.eval_prod] at h
      simpa using h.symm
    obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hprod0
    have hai₀ : a i₀ = 0 := by linear_combination -hi₀
    refine ⟨n, b i₀, hmn, ?_, ?_⟩
    · rw [hQn_prod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
    · simpa [hai₀, norm_neg] using hab i₀
  choose nm wm hnm hwm_root hwm_norm using hroots_seq
  -- Lift each `(t (nm m), wm m)` to a point `x m ∈ zeroLocus ℂ P` via Lying Over + Nullstellensatz.
  have hlift_pt : ∀ (t₀ : Fin s → ℂ) (w₀ : ℂ), (Q.map (eval t₀)).eval w₀ = 0 →
      ∃ x : Fin R → ℂ, x ∈ zeroLocus ℂ P ∧ (∀ l, eval x (y l) = t₀ l) ∧ eval x h = w₀ := by
    intro t₀ w₀ hQw₀
    let Rh : Subalgebra (MvPolynomial (Fin s) ℂ) A :=
      (Polynomial.aeval (Ideal.Quotient.mk P h)).range
    let φ : Polynomial (MvPolynomial (Fin s) ℂ) →+* Rh :=
      (Polynomial.aeval (Ideal.Quotient.mk P h)).rangeRestrict.toRingHom
    have hφ_surj : Function.Surjective φ := fun z ↦ ⟨z.2.choose, Subtype.ext z.2.choose_spec⟩
    have hφ_ker : RingHom.ker φ = Ideal.span {Q} := by
      rw [← hQ_ker]; ext p; simp [φ, Subtype.ext_iff]
    let ψ : Polynomial (MvPolynomial (Fin s) ℂ) →+* ℂ := Polynomial.eval₂RingHom (eval t₀) w₀
    have hker_le : RingHom.ker φ ≤ RingHom.ker ψ := by
      rw [hφ_ker, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simpa [ψ, Polynomial.eval_map] using hQw₀
    let eQ := RingHom.quotientKerEquivOfSurjective hφ_surj
    let ψ_bar : Rh →+* ℂ :=
      (Ideal.Quotient.lift (RingHom.ker φ) ψ fun p hp ↦
        RingHom.mem_ker.mp (hker_le hp)).comp eQ.symm.toRingHom
    have hψ_bar_φ : ∀ p : Polynomial (MvPolynomial (Fin s) ℂ), ψ_bar (φ p) = ψ p := fun p ↦ by
      have he : eQ.symm (φ p) = Ideal.Quotient.mk (RingHom.ker φ) p :=
        eQ.injective (by rw [eQ.apply_symm_apply]; rfl)
      dsimp only [ψ_bar, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [he]
      exact Ideal.Quotient.lift_mk (RingHom.ker φ) ψ (fun p hp ↦ RingHom.mem_ker.mp (hker_le hp))
    have hψ_bar_surj : Function.Surjective ψ_bar := fun z ↦
      ⟨φ (Polynomial.C (C z)), by rw [hψ_bar_φ]; simp [ψ]⟩
    let mh : Ideal Rh := RingHom.ker ψ_bar
    have _ : mh.IsMaximal := RingHom.ker_isMaximal_of_surjective ψ_bar hψ_bar_surj
    have _ : Algebra.IsIntegral Rh A := Algebra.IsIntegral.tower_top (MvPolynomial (Fin s) ℂ)
    have hker_alg : RingHom.ker (algebraMap Rh A) ≤ mh := fun z hz ↦ by
      rw [show z = 0 from Subtype.ext hz]; exact Submodule.zero_mem mh
    obtain ⟨MA, hMA_max, hMA_under⟩ :=
      Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) mh hker_alg
    let Mfull : Ideal (MvPolynomial (Fin R) ℂ) := MA.comap (Ideal.Quotient.mk P)
    have hMfull_max : Mfull.IsMaximal :=
      Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    obtain ⟨x, hx_eq⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal (K := ℂ) hMfull_max
    refine ⟨x, ?_, ?_, ?_⟩
    · intro p hp
      have hpM : p ∈ Mfull := by
        change Ideal.Quotient.mk P p ∈ MA
        rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hp]
        exact Submodule.zero_mem MA
      exact (mem_vanishingIdeal_singleton_iff x p).mp (hx_eq ▸ hpM)
    · intro l
      let u : Polynomial (MvPolynomial (Fin s) ℂ) := Polynomial.C (X l - C (t₀ l))
      have hu_MA : (φ u : A) ∈ MA := by
        have hu' : φ u ∈ MA.under Rh :=
          hMA_under.symm ▸ (show ψ_bar (φ u) = 0 by rw [hψ_bar_φ]; simp [u, ψ])
        exact hu'
      have hu_val : (φ u : A) = Ideal.Quotient.mk P (y l - C (t₀ l)) := by
        change Polynomial.aeval (Ideal.Quotient.mk P h) u = _
        simp only [u, Polynomial.aeval_C]
        change g₀ (X l - C (t₀ l)) = _
        rw [hg₀_eq, map_sub, aeval_X, aeval_C, algebraMap_eq]
      have hmem : y l - C (t₀ l) ∈ Mfull := by
        change Ideal.Quotient.mk P (y l - C (t₀ l)) ∈ MA; rwa [← hu_val]
      rw [hx_eq, mem_vanishingIdeal_singleton_eval_iff, map_sub, eval_C, sub_eq_zero] at hmem
      exact hmem
    · let v : Polynomial (MvPolynomial (Fin s) ℂ) := Polynomial.X - Polynomial.C (C w₀)
      have hv_MA : (φ v : A) ∈ MA := by
        have hv' : φ v ∈ MA.under Rh :=
          hMA_under.symm ▸ (show ψ_bar (φ v) = 0 by rw [hψ_bar_φ]; simp [v, ψ])
        exact hv'
      have hv_val : (φ v : A) = Ideal.Quotient.mk P (h - C w₀) := by
        change Polynomial.aeval (Ideal.Quotient.mk P h) v = _
        simp only [v, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        change Ideal.Quotient.mk P h - g₀ (C w₀) = _
        rw [hg₀_eq, aeval_C, algebraMap_eq, map_sub]
      have hmem : h - C w₀ ∈ Mfull := by
        change Ideal.Quotient.mk P (h - C w₀) ∈ MA; rwa [← hv_val]
      rw [hx_eq, mem_vanishingIdeal_singleton_eval_iff, map_sub, eval_C, sub_eq_zero] at hmem
      exact hmem
  choose xm hxm_zero hxm_y hxm_h using fun m ↦ hlift_pt (t (nm m)) (wm m) (hwm_root m)
  have hxm_bd : ∀ m, xm m ∈ Metric.closedBall (0 : Fin R → ℂ) Cbd := fun m ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hC (xm m) (hxm_zero m) fun l ↦ by rw [hxm_y m l]; exact ht_norm (nm m) l
  obtain ⟨xstar, _, φsub, hφ_mono, hxstar_tendsto⟩ :=
    (isCompact_closedBall (0 : Fin R → ℂ) Cbd).tendsto_subseq hxm_bd
  -- Prove `xstar ∈ Z₀` and `eval xstar h = 0`, forcing `xstar = 0`.
  have hxstar_zero : xstar ∈ zeroLocus ℂ P := fun p hp ↦ by
    rw [aeval_eq_eval_field]
    have htend : Filter.Tendsto (fun m ↦ eval (xm (φsub m)) p) Filter.atTop (𝓝 (eval xstar p)) :=
      (continuous_eval_mvPoly p).continuousAt.tendsto.comp hxstar_tendsto
    have hconst : (fun m ↦ eval (xm (φsub m)) p) = fun _ ↦ (0 : ℂ) := funext fun m ↦ by
      have h := hxm_zero (φsub m) p hp
      rwa [aeval_eq_eval_field] at h
    rw [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hnm_tendsto : Filter.Tendsto (fun m ↦ nm (φsub m)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun N ↦ ?_
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    exact le_trans hm (le_trans (hφ_mono.id_le m) (hnm (φsub m)))
  have hxstar_y : ∀ l, eval xstar (y l) = 0 := fun l ↦ by
    have h1 : Filter.Tendsto (fun m ↦ eval (xm (φsub m)) (y l)) Filter.atTop
        (𝓝 (eval xstar (y l))) :=
      (continuous_eval_mvPoly (y l)).continuousAt.tendsto.comp hxstar_tendsto
    have h2 : Filter.Tendsto (fun m ↦ eval (xm (φsub m)) (y l)) Filter.atTop (𝓝 0) := by
      have ht := (tendsto_pi_nhds.mp (ht_tendsto.comp hnm_tendsto)) l
      exact ht.congr fun m ↦ (hxm_y (φsub m) l).symm
    exact tendsto_nhds_unique h1 h2
  have hxstar_h : eval xstar h = 0 := by
    have h1 : Filter.Tendsto (fun m ↦ eval (xm (φsub m)) h) Filter.atTop (𝓝 (eval xstar h)) :=
      (continuous_eval_mvPoly h).continuousAt.tendsto.comp hxstar_tendsto
    have h2 : Filter.Tendsto (fun m ↦ eval (xm (φsub m)) h) Filter.atTop (𝓝 0) := by
      have hnorm0 : Filter.Tendsto (fun m ↦ ‖wm (φsub m)‖) Filter.atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ le_of_lt (hwm_norm (φsub m))) ?_
        have hsub_atTop : Filter.Tendsto φsub Filter.atTop Filter.atTop := hφ_mono.tendsto_atTop
        have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [one_div]
        exact hinv.comp hsub_atTop
      have hw0 : Filter.Tendsto (fun m ↦ wm (φsub m)) Filter.atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
      exact hw0.congr fun m ↦ (hxm_h (φsub m)).symm
    exact tendsto_nhds_unique h1 h2
  have hxstar_eq0 : xstar = 0 := by
    by_contra hne
    have h1 := hh_sep xstar ⟨hxstar_zero, hxstar_y⟩ hne
    rw [hxstar_h] at h1
    exact zero_ne_one h1
  rw [hxstar_eq0] at hxstar_tendsto
  obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_nhds.mp hxstar_tendsto ε hε).exists
  refine ⟨xm (φsub m₀), hxm_zero (φsub m₀), ?_, hm₀⟩
  intro h0
  have hyl := hxm_y (φsub m₀) ⟨0, hs_pos⟩
  rw [h0, hy0 ⟨0, hs_pos⟩] at hyl
  dsimp [t] at hyl
  have hcast_ne : ((nm (φsub m₀) : ℂ) + 1) ≠ 0 := by
    have : ((nm (φsub m₀) : ℂ) + 1) = (((nm (φsub m₀) + 1 : ℕ) : ℂ)) := by push_cast; ring
    rw [this]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact inv_ne_zero hcast_ne hyl.symm

/-- **Euclidean non-isolation of positive-dimensional complex irreducible varieties**: if `P` is a
prime ideal in `ℂ[X_1, ..., X_R]` strictly contained in `vanishingIdeal ℂ {a}`, then every
Euclidean ball around `a` contains a point of `zeroLocus ℂ P` distinct from `a`. -/
theorem exists_mem_ball_ne_zeroLocus_of_prime_lt {R : ℕ}
    (P : Ideal (MvPolynomial (Fin R) ℂ)) (hP : P.IsPrime)
    (a : Fin R → ℂ) (hP_lt : P < vanishingIdeal ℂ {a}) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin R → ℂ, x ∈ zeroLocus ℂ P ∧ x ≠ a ∧ dist x a < ε := by
  let τ := shiftEquiv a
  let P₀ : Ideal (MvPolynomial (Fin R) ℂ) := P.comap τ.symm.toRingHom
  have hP₀_prime : P₀.IsPrime := hP.comap _
  have hP₀_lt : P₀ < vanishingIdeal ℂ {(0 : Fin R → ℂ)} := by
    refine lt_of_le_of_ne ?_ ?_
    · intro p hp
      rw [mem_vanishingIdeal_singleton_eval_iff]
      have h0 := (mem_vanishingIdeal_singleton_eval_iff a (τ.symm p)).mp (le_of_lt hP_lt hp)
      rwa [eval_shiftEquiv_symm, sub_self] at h0
    · intro heq
      apply ne_of_lt hP_lt
      ext p
      refine ⟨fun hp ↦ le_of_lt hP_lt hp, fun hp ↦ ?_⟩
      have hτp : τ p ∈ vanishingIdeal ℂ {(0 : Fin R → ℂ)} := by
        rw [mem_vanishingIdeal_singleton_eval_iff, eval_shiftEquiv, zero_add]
        exact (mem_vanishingIdeal_singleton_eval_iff a p).mp hp
      rw [← heq] at hτp
      have hmem : τ.symm (τ p) ∈ P := hτp
      rwa [AlgEquiv.symm_apply_apply] at hmem
  obtain ⟨u, hu_zero, hu_ne, hu_dist⟩ :=
    exists_mem_ball_ne_zeroLocus_of_prime_lt_zero P₀ hP₀_prime hP₀_lt hε
  refine ⟨u + a, ?_, fun h ↦ hu_ne (by simpa using congrArg (· - a) h),
    by simpa [dist_eq_norm] using hu_dist⟩
  intro p hp
  rw [aeval_eq_eval_field]
  have h0 := hu_zero (τ p) (by change τ.symm (τ p) ∈ P; simpa using hp)
  rwa [aeval_eq_eval_field, eval_shiftEquiv] at h0

/-- **Nonvanishing of the formal Jacobian determinant at an isolated complex zero**: if a square
complex polynomial system `F : Fin R → MvPolynomial (Fin R) ℂ` has an isolated complex zero `a`,
then its formal Jacobian determinant `(jacobiMatrix F).det` is nonzero. -/
theorem det_jacobiMatrix_ne_zero_of_isIsolatedZero {R : ℕ}
    (F : Fin R → MvPolynomial (Fin R) ℂ) {a : Fin R → ℂ} (ha : IsIsolatedZero F a) :
    (jacobiMatrix F).det ≠ 0 := by
  by_cases hR : R = 0
  · subst hR
    simp
  have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR
  obtain ⟨ha_zero, U, hU_nhds, hU_iso⟩ := isIsolatedZero_iff.mp ha
  let τ := shiftEquiv a
  let F₀ : Fin R → MvPolynomial (Fin R) ℂ := fun i ↦ τ (F i)
  have hF₀0 : ∀ i, eval 0 (F₀ i) = 0 := fun i ↦ by
    rw [eval_shiftEquiv, zero_add]
    exact ha_zero i
  have hF₀_inj : Function.Injective (MvPolynomial.aeval (R := ℂ) F₀) := by
    by_contra hdep
    obtain ⟨P, hP_prime, hI_le_P, hP_lt⟩ :=
      exists_prime_lt_vanishingIdeal_zero_of_not_injective hR1 F₀ hF₀0 hdep
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    obtain ⟨u, hu_zero, hu_ne, hu_dist⟩ :=
      exists_mem_ball_ne_zeroLocus_of_prime_lt_zero P hP_prime hP_lt hε
    have hua_mem : u + a ∈ U := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hu_dist)
    have hua_zero : ∀ i, eval (u + a) (F i) = 0 := fun i ↦ by
      rw [← eval_shiftEquiv a u]
      have h := hu_zero (F₀ i) (hI_le_P (Ideal.subset_span ⟨i, rfl⟩))
      rwa [aeval_eq_eval_field] at h
    exact hu_ne (by simpa using congrArg (· - a) (hU_iso (u + a) hua_mem hua_zero))
  have hF_inj : Function.Injective (MvPolynomial.aeval (R := ℂ) F) := by
    have hcomp :
        MvPolynomial.aeval (R := ℂ) F₀ = τ.toAlgHom.comp (MvPolynomial.aeval (R := ℂ) F) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [F₀]
    intro p q hpq
    apply hF₀_inj
    rw [hcomp, AlgHom.comp_apply, AlgHom.comp_apply, hpq]
  exact det_jacobiMatrix_ne_zero_of_algIndependent F hF_inj

/-- A nonzero multivariate complex polynomial cannot vanish identically on any nonempty open subset
of `Fin R → ℂ`. -/
theorem exists_mem_open_eval_ne_zero : ∀ {R : ℕ} {P : MvPolynomial (Fin R) ℂ}
    (_hP : P ≠ 0) {U : Set (Fin R → ℂ)} (_hU : IsOpen U) (_hne : U.Nonempty),
    ∃ x ∈ U, eval x P ≠ 0
  | 0, P, hP, U, _, ⟨x, hx⟩ => by
    refine ⟨x, hx, ?_⟩
    have hC : P = C (P.coeff 0) := eq_C_of_isEmpty P
    rw [hC, eval_C]
    intro hc0
    exact hP (by rw [hC, hc0, map_zero])
  | R + 1, P, hP, U, hU, ⟨x₀, hx₀⟩ => by
    classical
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    let Q : Polynomial (MvPolynomial (Fin R) ℂ) := finSuccEquiv ℂ R P
    have hQne : Q ≠ 0 := by
      intro h0
      exact hP ((finSuccEquiv ℂ R).injective (h0.trans (map_zero _).symm))
    have hlc_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
    let U' : Set (Fin R → ℂ) := Metric.ball (fun j : Fin R ↦ x₀ j.succ) ε
    have hU'_open : IsOpen U' := Metric.isOpen_ball
    have hU'_ne : U'.Nonempty := ⟨fun j ↦ x₀ j.succ, Metric.mem_ball_self hε⟩
    obtain ⟨y, hyU', hy_ne⟩ := exists_mem_open_eval_ne_zero hlc_ne hU'_open hU'_ne
    let q : Polynomial ℂ := Q.map (eval y)
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hc : q.coeff Q.natDegree = 0 := by rw [hq0]; simp
      rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff] at hc
      exact hy_ne hc
    have hball_inf : (Metric.ball (x₀ 0) ε).Infinite := by
      refine Set.infinite_of_injective_forall_mem
        (f := fun n : ℕ ↦ x₀ 0 + (ε / (n + 2) : ℝ)) ?_ ?_
      · intro a b hab
        have h1 : ((ε / (a + 2) : ℝ) : ℂ) = ((ε / (b + 2) : ℝ) : ℂ) := by
          simpa using congrArg (· - x₀ 0) hab
        have h2 : ε / ((a : ℝ) + 2) = ε / ((b : ℝ) + 2) := Complex.ofReal_injective h1
        have h3 : ((a : ℝ) + 2) = ((b : ℝ) + 2) := by
          have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
          have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
          field_simp [ne_of_gt ha, ne_of_gt hb] at h2
          linarith
        exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
      · intro n
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have hgt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact div_lt_self hε hgt
    obtain ⟨z, hz_ball, hz_not_root⟩ := (hball_inf.sdiff q.roots.toFinset.finite_toSet).nonempty
    let x : Fin (R + 1) → ℂ := Fin.cons z y
    have hx_ball : x ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [x] using Metric.mem_ball.mp hz_ball
      · intro j
        have hy_dist : dist y (fun k : Fin R ↦ x₀ k.succ) < ε := Metric.mem_ball.mp hyU'
        simpa [x] using (dist_pi_lt_iff hε).mp hy_dist j
    refine ⟨x, hball hx_ball, ?_⟩
    have hev_eq : ∀ P₀ : MvPolynomial (Fin (R + 1)) ℂ,
        eval x P₀ = ((finSuccEquiv ℂ R P₀).map (eval y)).eval z := fun P₀ ↦ by
      induction P₀ using MvPolynomial.induction_on with
      | C c =>
        have hc : finSuccEquiv ℂ R (C c) = Polynomial.C (C c) := by
          rw [← algebraMap_eq, AlgEquiv.commutes]
          rfl
        simp [hc]
      | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
      | mul_X p₁ i h₁ =>
        refine Fin.cases ?_ ?_ i
        · simp [x, h₁, finSuccEquiv_X_zero]
        · intro j
          simp [x, h₁, finSuccEquiv_X_succ]
    rw [hev_eq P]
    intro h0
    exact hz_not_root (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0))

end EuclideanNonIsolation

end AlgebraicGeometry

end PaperLib
