module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Nullstellensatz

import PaperLib.RingTheory.MvPolynomial.ProjectiveHomogenization
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Affine Bézout's Theorem, Total-Degree Start Systems, and Linear Homotopy

This module develops reusable commutative-algebraic infrastructure for affine Bézout's theorem,
total-degree start systems, and linear polynomial homotopy in `MvPolynomial (Fin n) K`. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Isolated affine zeros**: `PaperLib.AlgebraicGeometry.AffineSpace.IsIsolatedZero` characterizes
   an isolated solution of `F : Fin n → MvPolynomial (Fin n) K` via
   `vanishingIdeal K {p} ∈ (Ideal.span (Set.range F)).minimalPrimes`, and
   `PaperLib.AlgebraicGeometry.AffineSpace.isIsolatedZero_of_finite_zeroLocus` deduces isolation
   from finiteness over algebraically closed fields.
2. **Affine Bézout's theorem**:
   `PaperLib.AlgebraicGeometry.AffineSpace.card_le_prod_totalDegree_of_isIsolatedZero` proves
   `S.card ≤ ∏ i, d i` over any field `K` for every finite set `S` of isolated zeros when
   `(F i).totalDegree ≤ d i`, with algebraically closed corollary
   `PaperLib.AlgebraicGeometry.AffineSpace.ncard_zeroLocus_le_prod_of_finite`.
3. **Total-degree start systems and linear homotopy**:
   `PaperLib.AlgebraicGeometry.AffineSpace.totalDegreeStartSystem`,
   `PaperLib.AlgebraicGeometry.AffineSpace.finite_zeroLocus_totalDegreeStartSystem`,
   `PaperLib.AlgebraicGeometry.AffineSpace.ncard_zeroLocus_totalDegreeStartSystem`,
   `PaperLib.AlgebraicGeometry.AffineSpace.ncard_zeroLocus_totalDegreeStartSystem_of_charZero`,
   and `PaperLib.AlgebraicGeometry.AffineSpace.linearHomotopy` with endpoint and degree lemmas.
4. **Witnesses**:
   `PaperLib.AlgebraicGeometry.AffineSpace.exists_bezout_sharpness_witness_complex` and
   `PaperLib.AlgebraicGeometry.AffineSpace.exists_infinite_zeroLocus_of_nonisolated`.

## Main definitions

* `PaperLib.AlgebraicGeometry.AffineSpace.IsIsolatedZero`: isolated affine zero predicate for
  a square polynomial system `F : Fin n → MvPolynomial (Fin n) K` at `p : Fin n → K`.
* `PaperLib.AlgebraicGeometry.AffineSpace.totalDegreeStartSystem`: the total-degree start system
  `i ↦ X i ^ d i - C (a i)`.
* `PaperLib.AlgebraicGeometry.AffineSpace.linearHomotopy`: the linear polynomial homotopy
  `i ↦ C (1 - t) * F i + C (γ * t) * G i`.

## Main results

* `PaperLib.AlgebraicGeometry.AffineSpace.isIsolatedZero_def`,
  `PaperLib.AlgebraicGeometry.AffineSpace.isIsolatedZero_iff`,
  `PaperLib.AlgebraicGeometry.AffineSpace.IsIsolatedZero.eval_eq_zero`,
  `PaperLib.AlgebraicGeometry.AffineSpace.IsIsolatedZero.vanishingIdeal_mem_minimalPrimes`,
  `PaperLib.AlgebraicGeometry.AffineSpace.isIsolatedZero_of_finite_zeroLocus`.
* `PaperLib.AlgebraicGeometry.AffineSpace.card_le_prod_totalDegree_of_isIsolatedZero`,
  `PaperLib.AlgebraicGeometry.AffineSpace.ncard_zeroLocus_le_prod_of_finite`.
* `PaperLib.AlgebraicGeometry.AffineSpace.totalDegreeStartSystem_def`,
  `PaperLib.AlgebraicGeometry.AffineSpace.totalDegreeStartSystem_apply`,
  `PaperLib.AlgebraicGeometry.AffineSpace.eval_totalDegreeStartSystem`,
  `PaperLib.AlgebraicGeometry.AffineSpace.mem_zeroLocus_totalDegreeStartSystem_iff`,
  `PaperLib.AlgebraicGeometry.AffineSpace.totalDegree_totalDegreeStartSystem_le`,
  `PaperLib.AlgebraicGeometry.AffineSpace.finite_zeroLocus_totalDegreeStartSystem`,
  `PaperLib.AlgebraicGeometry.AffineSpace.ncard_zeroLocus_totalDegreeStartSystem`,
  `PaperLib.AlgebraicGeometry.AffineSpace.ncard_zeroLocus_totalDegreeStartSystem_of_charZero`.
* `PaperLib.AlgebraicGeometry.AffineSpace.linearHomotopy_def`,
  `PaperLib.AlgebraicGeometry.AffineSpace.linearHomotopy_apply`,
  `PaperLib.AlgebraicGeometry.AffineSpace.eval_linearHomotopy`,
  `PaperLib.AlgebraicGeometry.AffineSpace.eval_linearHomotopy_zero`,
  `PaperLib.AlgebraicGeometry.AffineSpace.eval_linearHomotopy_one`,
  `PaperLib.AlgebraicGeometry.AffineSpace.mem_zeroLocus_linearHomotopy_zero_iff`,
  `PaperLib.AlgebraicGeometry.AffineSpace.mem_zeroLocus_linearHomotopy_one_iff`,
  `PaperLib.AlgebraicGeometry.AffineSpace.totalDegree_linearHomotopy_le`.
* `PaperLib.AlgebraicGeometry.AffineSpace.exists_bezout_sharpness_witness_complex`,
  `PaperLib.AlgebraicGeometry.AffineSpace.exists_infinite_zeroLocus_of_nonisolated`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Springer, 1998, doi:10.1007/978-1-4612-1700-8.
* D. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, 3rd ed., Springer,
  2007, doi:10.1007/978-0-387-35651-8.
* J. Heintz, *Definability and fast quantifier elimination in algebraically closed fields*,
  Theoretical Computer Science 24(3) (1983), 239--277, doi:10.1016/0304-3975(83)90002-6.
* J. Schmid, *On the affine Bezout inequality*, Manuscripta Mathematica 88 (1995), 225--232,
  doi:10.1007/bf02567819.
-/

public section

open MvPolynomial

namespace PaperLib.AlgebraicGeometry.AffineSpace

section IsolatedZeros

/-- A point `p : Fin n → K` is an *isolated zero* of a polynomial system
`F : Fin n → MvPolynomial (Fin n) K` if `p` is a common zero of `F` and its maximal vanishing
ideal `vanishingIdeal K {p}` is a minimal prime over `Ideal.span (Set.range F)`. -/
def IsIsolatedZero (K : Type*) [Field K] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) K) (p : Fin n → K) : Prop :=
  (∀ i, eval p (F i) = 0) ∧ vanishingIdeal K {p} ∈ (Ideal.span (Set.range F)).minimalPrimes

/-- Definitional unfolding of `IsIsolatedZero`. -/
theorem isIsolatedZero_def (K : Type*) [Field K] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) K) (p : Fin n → K) :
    IsIsolatedZero K F p = ((∀ i, eval p (F i) = 0) ∧
      vanishingIdeal K {p} ∈ (Ideal.span (Set.range F)).minimalPrimes) := by rw [IsIsolatedZero]

/-- Equivalence characterization of `IsIsolatedZero`. -/
theorem isIsolatedZero_iff (K : Type*) [Field K] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) K) (p : Fin n → K) :
    IsIsolatedZero K F p ↔ (∀ i, eval p (F i) = 0) ∧
      vanishingIdeal K {p} ∈ (Ideal.span (Set.range F)).minimalPrimes := by rw [IsIsolatedZero]

/-- An isolated zero `p` of `F` vanishes on every component polynomial `F i`. -/
theorem IsIsolatedZero.eval_eq_zero {K : Type*} [Field K] {n : ℕ}
    {F : Fin n → MvPolynomial (Fin n) K} {p : Fin n → K}
    (hp : IsIsolatedZero K F p) (i : Fin n) : eval p (F i) = 0 :=
  ((isIsolatedZero_iff K F p).mp hp).1 i

/-- The maximal vanishing ideal of an isolated zero `p` of `F` is a minimal prime over
`Ideal.span (Set.range F)`. -/
theorem IsIsolatedZero.vanishingIdeal_mem_minimalPrimes {K : Type*} [Field K] {n : ℕ}
    {F : Fin n → MvPolynomial (Fin n) K} {p : Fin n → K}
    (hp : IsIsolatedZero K F p) :
    vanishingIdeal K {p} ∈ (Ideal.span (Set.range F)).minimalPrimes :=
  ((isIsolatedZero_iff K F p).mp hp).2

/-- Over an algebraically closed field, if the common zero locus of
`F : Fin n → MvPolynomial (Fin n) K` is finite, then every common zero is isolated. -/
theorem isIsolatedZero_of_finite_zeroLocus {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {F : Fin n → MvPolynomial (Fin n) K}
    (hfin : {x : Fin n → K | ∀ i, eval x (F i) = 0}.Finite)
    {p : Fin n → K} (hp : ∀ i, eval p (F i) = 0) : IsIsolatedZero K F p := by
  classical
  refine (isIsolatedZero_iff K F p).mpr ⟨hp, ⟨inferInstance, Ideal.span_le.mpr ?_⟩,
    fun P ⟨hPprime, hIP⟩ hPm ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (mem_vanishingIdeal_singleton_iff p (F i)).mpr (by simpa [aeval_eq_eval] using hp i)
  · let Z : Finset (Fin n → K) := hfin.toFinset
    have hVsub : zeroLocus K P ⊆ (Z : Set (Fin n → K)) := fun x hx ↦
      (Set.Finite.mem_toFinset hfin).mpr fun i ↦ by
        simpa [aeval_eq_eval] using hx (F i) (hIP (Ideal.subset_span ⟨i, rfl⟩))
    have hinf_le : (Z.inf fun q ↦ vanishingIdeal K {q}) ≤ P := by
      rw [← IsPrime.vanishingIdeal_zeroLocus (K := K) P]
      intro r hr; rw [mem_vanishingIdeal_iff]; intro x hx
      exact (mem_vanishingIdeal_singleton_iff x r).mp
        (Finset.inf_le (f := fun q ↦ vanishingIdeal K {q}) (hVsub hx) hr)
    obtain ⟨q, _, hqP⟩ := hPprime.inf_le'.mp hinf_le
    have hqMax : (vanishingIdeal K {q} : Ideal (MvPolynomial (Fin n) K)).IsMaximal := inferInstance
    have hpMax : (vanishingIdeal K {p} : Ideal (MvPolynomial (Fin n) K)).IsMaximal := inferInstance
    rw [← hqMax.eq_of_le hpMax.ne_top (hqP.trans hPm), hqMax.eq_of_le hPprime.ne_top hqP]

end IsolatedZeros

section AffineBezout

private theorem card_le_prod_of_exists_degree_zero {K : Type*} [Field K] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ) (hd : ∀ i, (F i).totalDegree ≤ d i)
    (S : Finset (Fin n → K)) (hS : ∀ p ∈ S, IsIsolatedZero K F p)
    {i₀ : Fin n} (hi₀ : d i₀ = 0) : S.card ≤ ∏ i : Fin n, d i := by
  classical
  have hc : F i₀ = C ((F i₀).coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp (hi₀ ▸ hd i₀))
  by_cases hc0 : (F i₀).coeff 0 = 0
  · by_cases hSne : S.Nonempty
    · exfalso; obtain ⟨p, hpS⟩ := hSne
      have hFi0 : F i₀ = 0 := by rw [hc, hc0, map_zero]
      let s : Finset (MvPolynomial (Fin n) K) := (Finset.univ.erase i₀).image F
      have hspan : Ideal.span (s : Set (MvPolynomial (Fin n) K)) = Ideal.span (Set.range F) := by
        refine le_antisymm (Ideal.span_mono fun x hx ↦ ?_) (Ideal.span_le.mpr ?_)
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact ⟨j, rfl⟩
        · rintro _ ⟨j, rfl⟩; by_cases hj : j = i₀
          · subst hj; rw [hFi0]; exact (Ideal.span _).zero_mem
          · exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem F
              (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)))
      have hmin := ((isIsolatedZero_iff K F p).mp (hS p hpS)).2
      rw [← hspan] at hmin
      have hht_eq : (vanishingIdeal K {p} : Ideal (MvPolynomial (Fin n) K)).height = n := by
        rw [MvPolynomial.height_eq_natCard_of_isMaximal, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hcard_le : s.card ≤ n - 1 := Finset.card_image_le.trans <| by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
      have hle : (n : ℕ∞) ≤ (n - 1 : ℕ) := hht_eq ▸
        (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans
          (by exact_mod_cast hcard_le)
      have hn_pos : 0 < n := Fin.pos i₀
      norm_cast at hle; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]; exact Nat.zero_le _
  · have hS_empty : S = ∅ := Finset.eq_empty_of_forall_notMem fun p hpS ↦ by
      have hev := ((isIsolatedZero_iff K F p).mp (hS p hpS)).1 i₀
      rw [hc, eval_C] at hev; exact hc0 hev
    rw [hS_empty, Finset.card_empty]; exact Nat.zero_le _

private noncomputable def homogHomotopy {K : Type*} [CommRing K] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ) (i : Fin n) :
    MvPolynomial (Fin (n + 1)) (Polynomial K) :=
  C (1 - Polynomial.X) * (projHomogenize n (d i) (F i)).map Polynomial.C +
    C Polynomial.X * (X i.succ ^ d i - X 0 ^ d i)

private theorem isHomogeneous_homogHomotopy {K : Type*} [CommRing K] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ) (i : Fin n) :
    (homogHomotopy F d i).IsHomogeneous (d i) :=
  (((isHomogeneous_projHomogenize n (d i) (F i)).map Polynomial.C).C_mul _).add
    (((isHomogeneous_X_pow i.succ (d i)).sub (isHomogeneous_X_pow 0 (d i))).C_mul _)

private noncomputable abbrev polyHomSub (R : Type*) [CommRing R] (n m : ℕ) : Type _ :=
  Submodule R (homogeneousSubmodule (Fin (n + 1)) R m)

private noncomputable abbrev polyHomQuot {R : Type*} [CommRing R] {n m : ℕ}
    (J : Submodule R (homogeneousSubmodule (Fin (n + 1)) R m)) : Type _ :=
  homogeneousSubmodule (Fin (n + 1)) R m ⧸ J

private noncomputable def polyHomSpan {R : Type*} [CommRing R] {n m : ℕ}
    (s : Set (homogeneousSubmodule (Fin (n + 1)) R m)) : polyHomSub R n m :=
  Submodule.span R s

private noncomputable def sliceSubmodule {K : Type*} [CommRing K] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ) (m : ℕ) (hm : ∀ i, d i ≤ m) :
    polyHomSub (Polynomial K) n m :=
  polyHomSpan <|
    Set.range fun p : (i : Fin n) × homogeneousSubmodule (Fin (n + 1)) (Polynomial K) (m - d i) ↦
      ⟨p.2.1 * homogHomotopy F d p.1,
        (mem_homogeneousSubmodule m _).mpr <| by
          have hm1 : (p.2.1).IsHomogeneous (m - d p.1) := (mem_homogeneousSubmodule _ _).mp p.2.2
          simpa [Nat.sub_add_cancel (hm p.1)] using hm1.mul (isHomogeneous_homogHomotopy F d p.1)⟩

private noncomputable def redMon {K : Type*} [CommRing K] {n : ℕ} (d : Fin n → ℕ)
    (m : ℕ) (hm_sum : ∑ i : Fin n, d i ≤ m) (e : (i : Fin n) → Fin (d i)) :
    homogeneousSubmodule (Fin (n + 1)) (Polynomial K) m :=
  let hsum_e_le : ∑ i : Fin n, (e i : ℕ) ≤ m :=
    (Finset.sum_le_sum fun i _ ↦ (e i).isLt.le).trans hm_sum
  ⟨X 0 ^ (m - ∑ i : Fin n, (e i : ℕ)) * ∏ i : Fin n, X i.succ ^ (e i : ℕ),
    (mem_homogeneousSubmodule m _).mpr <| by
      have hA := isHomogeneous_X_pow (R := Polynomial K) (0 : Fin (n + 1))
        (m - ∑ i : Fin n, (e i : ℕ))
      have hB : (∏ i : Fin n, X (R := Polynomial K) i.succ ^ (e i : ℕ)).IsHomogeneous
          (∑ i : Fin n, (e i : ℕ)) :=
        IsHomogeneous.prod _ _ (fun i ↦ (e i : ℕ)) fun i _ ↦ isHomogeneous_X_pow i.succ (e i)
      simpa [Nat.sub_add_cancel hsum_e_le] using hA.mul hB⟩

private theorem mem_redSpan_sup_t1 {K : Type*} [Field K] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ) (hd1 : ∀ i, 1 ≤ d i)
    (m : ℕ) (hm_sum : ∑ i : Fin n, d i ≤ m)
    (k : ℕ) (s : Fin (n + 1) →₀ ℕ) (hs : s.degree = m) (hk : ∑ i : Fin n, s i.succ ≤ k) :
    let hm : ∀ i, d i ≤ m := fun i ↦
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j)) (Finset.mem_univ i)).trans hm_sum
    let J := sliceSubmodule F d m hm
    let Q := polyHomQuot J
    let N : Submodule (Polynomial K) Q :=
      Submodule.span (Polynomial K) (Set.range fun e ↦ J.mkQ (redMon d m hm_sum e))
    let t1 : Ideal (Polynomial K) := Ideal.span {Polynomial.X - 1}
    J.mkQ ⟨monomial s (1 : Polynomial K), isHomogeneous_monomial 1 hs⟩ ∈
      N ⊔ t1 • (⊤ : Submodule (Polynomial K) Q) := by
  intro hm J Q N t1
  let R := Polynomial K
  let H := homogeneousSubmodule (Fin (n + 1)) R m
  let IProd := (i : Fin n) → Fin (d i)
  induction k using Nat.strong_induction_on generalizing s with | ind k ih =>
  by_cases hlt : ∀ i : Fin n, s i.succ < d i
  · let e : IProd := fun i ↦ ⟨s i.succ, hlt i⟩
    have hs0 : s 0 = m - ∑ i : Fin n, (e i : ℕ) := by
      have hdeg := hs; rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ] at hdeg
      change s 0 + ∑ i : Fin n, (e i : ℕ) = m at hdeg; omega
    have hsub : (⟨monomial s (1 : R), isHomogeneous_monomial 1 hs⟩ : H) = redMon d m hm_sum e := by
      apply Subtype.ext
      change (monomial s (1 : R) : MvPolynomial (Fin (n + 1)) R) = (redMon d m hm_sum e).1
      rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_succ, hs0]; rfl
    rw [hsub]; exact Submodule.mem_sup_left (Submodule.subset_span ⟨e, rfl⟩)
  · push Not at hlt; obtain ⟨i, hi⟩ := hlt
    let s' : Fin (n + 1) →₀ ℕ := s - Finsupp.single i.succ (d i)
    have hs_add : s' + Finsupp.single i.succ (d i) = s := by
      ext j; simp only [s', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hj : j = i.succ
      · subst hj; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hj]; omega
    have hs'_deg : s'.degree = m - d i := by
      have h1 := congrArg Finsupp.degree hs_add
      rw [map_add, Finsupp.degree_single, hs] at h1; omega
    let s'' : Fin (n + 1) →₀ ℕ := s' + Finsupp.single 0 (d i)
    have hs''_deg : s''.degree = m := by
      rw [map_add, Finsupp.degree_single, hs'_deg, Nat.sub_add_cancel (hm i)]
    have hs''_succ : ∑ j : Fin n, s'' j.succ = (∑ j : Fin n, s j.succ) - d i := by
      have h0 : ∀ j : Fin n, s'' j.succ = if j = i then s j.succ - d i else s j.succ := fun j ↦ by
        simp only [s'', s', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, Finsupp.single_eq_of_ne (Fin.succ_inj.ne.mpr hj)]
      rw [Finset.sum_congr rfl fun j _ ↦ h0 j,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, (if j = i then s j.succ - d i else s j.succ) =
          ∑ j ∈ Finset.univ.erase i, s j.succ :=
        Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      rw [hrest]; simp only [reduceIte,
        ← Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ s j.succ) (Finset.mem_univ i)]
      omega
    have hk_lt : ∑ j : Fin n, s'' j.succ < k := by
      rw [hs''_succ]
      have hpos : 0 < ∑ j : Fin n, s j.succ := lt_of_lt_of_le (hd1 i)
        (hi.trans (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (s j.succ)) (Finset.mem_univ i)))
      have hdi_pos : 0 < d i := hd1 i; omega
    have hIH := ih _ hk_lt s'' hs''_deg le_rfl
    let M : homogeneousSubmodule (Fin (n + 1)) R (m - d i) :=
      ⟨monomial s' (1 : R), isHomogeneous_monomial 1 hs'_deg⟩
    let diffHom : H :=
      ⟨M.1 * ((X i.succ ^ d i - X 0 ^ d i) - (projHomogenize n (d i) (F i)).map Polynomial.C),
        (mem_homogeneousSubmodule m _).mpr <| by
          have hM : M.1.IsHomogeneous (m - d i) := (mem_homogeneousSubmodule _ _).mp M.2
          have hB : (X (R := R) i.succ ^ d i - X 0 ^ d i).IsHomogeneous (d i) :=
            (isHomogeneous_X_pow i.succ (d i)).sub (isHomogeneous_X_pow 0 (d i))
          have hA : ((projHomogenize n (d i) (F i)).map Polynomial.C).IsHomogeneous (d i) :=
            (isHomogeneous_projHomogenize n (d i) (F i)).map Polynomial.C
          simpa [Nat.sub_add_cancel (hm i)] using hM.mul (hB.sub hA)⟩
    let mulHi : H :=
      ⟨M.1 * homogHomotopy F d i, (mem_homogeneousSubmodule m _).mpr <| by
        have hM : M.1.IsHomogeneous (m - d i) := (mem_homogeneousSubmodule _ _).mp M.2
        simpa [Nat.sub_add_cancel (hm i)] using hM.mul (isHomogeneous_homogHomotopy F d i)⟩
    have hdiff_eq : (⟨monomial s (1 : R), isHomogeneous_monomial 1 hs⟩ : H) -
        ⟨monomial s'' (1 : R), isHomogeneous_monomial 1 hs''_deg⟩ =
        mulHi - (Polynomial.X - (1 : Polynomial K)) • diffHom := by
      ext1; change monomial s (1 : R) - monomial s'' (1 : R) =
        M.1 * homogHomotopy F d i - (Polynomial.X - (1 : Polynomial K)) • diffHom.1
      have hM1 : monomial s (1 : R) = M.1 * X i.succ ^ d i := by
        rw [← hs_add, X_pow_eq_monomial]
        change monomial _ (1 : R) = monomial s' 1 * monomial _ 1
        rw [monomial_mul_monomial, mul_one]
      have hM2 : monomial s'' (1 : R) = M.1 * X 0 ^ d i := by
        dsimp [s'']; rw [X_pow_eq_monomial]
        change monomial _ (1 : R) = monomial s' 1 * monomial _ 1
        rw [monomial_mul_monomial, mul_one]
      rw [hM1, hM2, ← mul_sub]; dsimp [diffHom, homogHomotopy]; rw [smul_eq_C_mul]
      have hC1 : (C (1 - Polynomial.X) : MvPolynomial (Fin (n + 1)) R) = 1 - C Polynomial.X := by
        rw [map_sub, map_one]
      have hC2 : (C (Polynomial.X - 1) : MvPolynomial (Fin (n + 1)) R) = C Polynomial.X - 1 := by
        rw [map_sub, map_one]
      rw [hC1, hC2]; ring
    have hdiff_mkQ : J.mkQ ⟨monomial s (1 : R), isHomogeneous_monomial 1 hs⟩ -
        J.mkQ ⟨monomial s'' (1 : R), isHomogeneous_monomial 1 hs''_deg⟩ =
        -(Polynomial.X - (1 : Polynomial K)) • J.mkQ diffHom := by
      have hmulHi_mem : mulHi ∈ J := Submodule.subset_span ⟨⟨i, M⟩, rfl⟩
      rw [← map_sub, hdiff_eq, map_sub, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero J).mpr hmulHi_mem, zero_sub, map_smul, neg_smul]
    have hsmul_mem : -(Polynomial.X - (1 : Polynomial K)) • J.mkQ diffHom ∈
        t1 • (⊤ : Submodule R Q) :=
      Submodule.smul_mem_smul (Submodule.neg_mem _ (Ideal.subset_span rfl)) Submodule.mem_top
    have hres := add_mem (hdiff_mkQ ▸ Submodule.mem_sup_right hsmul_mem) hIH
    rwa [sub_add_cancel] at hres

private theorem exists_kill_redSpan {K : Type*} [Field K] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ) (hd1 : ∀ i, 1 ≤ d i)
    (m : ℕ) (hm_sum : ∑ i : Fin n, d i ≤ m) :
    let hm : ∀ i, d i ≤ m := fun i ↦
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j)) (Finset.mem_univ i)).trans hm_sum
    let J := sliceSubmodule F d m hm
    let Q := polyHomQuot J
    let N : Submodule (Polynomial K) Q :=
      Submodule.span (Polynomial K) (Set.range fun e ↦ J.mkQ (redMon d m hm_sum e))
    ∃ r : Polynomial K, r ≠ 0 ∧ ∀ y : Q, r • y ∈ N := by
  classical
  intro hm J Q N
  let R := Polynomial K
  let H := homogeneousSubmodule (Fin (n + 1)) R m
  let t1 : Ideal R := Ideal.span {Polynomial.X - 1}
  have htop_le : (⊤ : Submodule R Q) ≤ N ⊔ t1 • (⊤ : Submodule R Q) := by
    rintro q -; obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective J q
    have hsp : p ∈ Submodule.span R
        (Set.range (TauCeti.homogeneousMonomialBasis (σ := Fin (n + 1)) (R := R) m)) := by
      rw [(TauCeti.homogeneousMonomialBasis m).span_eq]; trivial
    induction hsp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨s, hs⟩, rfl⟩ := hx
      have hcoe : (TauCeti.homogeneousMonomialBasis (σ := Fin (n + 1)) (R := R) m ⟨s, hs⟩ : H) =
          ⟨monomial s (1 : R), isHomogeneous_monomial 1 hs⟩ :=
        Subtype.ext (TauCeti.coe_homogeneousMonomialBasis m ⟨s, hs⟩)
      rw [hcoe]
      exact mem_redSpan_sup_t1 F d hd1 m hm_sum (∑ i : Fin n, s i.succ) s hs le_rfl
    | zero => simp
    | add _ _ _ _ h₁ h₂ => exact (map_add J.mkQ _ _).symm ▸ add_mem h₁ h₂
    | smul a _ _ h₁ => exact (map_smul J.mkQ _ _).symm ▸ Submodule.smul_mem _ a h₁
  have hQN_le : (⊤ : Submodule R (Q ⧸ N)) ≤ t1 • (⊤ : Submodule R (Q ⧸ N)) := by
    rintro x -; obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective N x
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (htop_le (Submodule.mem_top : y ∈ ⊤))
    rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hu, zero_add]
    have hv' := Submodule.mem_map_of_mem (f := N.mkQ) hv
    rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] at hv'
  have : Module.Finite R H := inferInstance
  have : Module.Finite R Q := Module.Finite.quotient R J
  have : Module.Finite R (Q ⧸ N) := Module.Finite.quotient R N
  obtain ⟨r, hr1, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    t1 (⊤ : Submodule R (Q ⧸ N)) Module.Finite.fg_top hQN_le
  have hr_ne : r ≠ 0 := by
    rintro rfl; rw [zero_sub] at hr1
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (neg_mem_iff.mp hr1)
    have hev := congrArg (Polynomial.eval (1 : K)) hc
    rw [Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, sub_self, zero_mul] at hev; exact one_ne_zero hev
  exact ⟨r, hr_ne, fun y ↦ by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact hr0 _ Submodule.mem_top⟩

private theorem rank_quotient_torsion_le_prod {K : Type*} [Field K] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ) (hd1 : ∀ i, 1 ≤ d i)
    (m : ℕ) (hm_sum : ∑ i : Fin n, d i ≤ m) :
    let hm : ∀ i, d i ≤ m := fun i ↦
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j)) (Finset.mem_univ i)).trans hm_sum
    let J := sliceSubmodule F d m hm
    let Q := polyHomQuot J
    let Qtf := Q ⧸ Submodule.torsion (Polynomial K) Q
    ∃ (rk : ℕ) (_ : Module.Basis (Fin rk) (Polynomial K) Qtf), rk ≤ ∏ i : Fin n, d i := by
  classical
  intro hm J Q Qtf
  let R := Polynomial K
  let H := homogeneousSubmodule (Fin (n + 1)) R m
  let IProd := (i : Fin n) → Fin (d i)
  let N : Submodule R Q :=
    Submodule.span R (Set.range fun e : IProd ↦ J.mkQ (redMon d m hm_sum e))
  obtain ⟨r, hr_ne, hr_mem⟩ := exists_kill_redSpan F d hd1 m hm_sum
  have : Module.Finite R H := inferInstance
  have : Module.Finite R Q := Module.Finite.quotient R J
  have : Module.Finite R Qtf := Module.Finite.quotient R (Submodule.torsion R Q)
  obtain ⟨rk, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := R) (M := Qtf)
  refine ⟨rk, b, ?_⟩
  let L := FractionRing R
  let φ : Qtf →ₗ[R] (Fin rk → L) :=
    { toFun := fun y j ↦ algebraMap R L (b.repr y j)
      map_add' := fun y₁ y₂ ↦ by
        ext j; rw [map_add, Finsupp.coe_add, Pi.add_apply, map_add]; rfl
      map_smul' := fun a y ↦ by
        ext j; rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul,
          ← Algebra.smul_def]; rfl }
  let gens : Set (Fin rk → L) :=
    Set.range fun e : IProd ↦ φ ((Submodule.torsion R Q).mkQ (J.mkQ (redMon d m hm_sum e)))
  have hspan_top : Submodule.span L gens = ⊤ := by
    refine eq_top_iff.mpr fun v _ ↦ ?_
    have hv_sum : v = ∑ j : Fin rk, v j • Pi.single j (1 : L) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_sum]; refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (v j) ?_
    have hc_ne : algebraMap R L r ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr hr_ne
    have hsingle : Pi.single j (1 : L) = (algebraMap R L r)⁻¹ • φ (r • b j) := by
      ext k
      rw [Pi.smul_apply, smul_eq_mul, map_smul]
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Algebra.smul_def]
      rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul, Module.Basis.repr_self]
      by_cases hjk : k = j
      · subst hjk; rw [Finsupp.single_eq_same, map_one, Pi.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hjk, map_zero, Pi.single_eq_of_ne hjk]
    rw [hsingle]; refine Submodule.smul_mem _ _ ?_
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective (Submodule.torsion R Q) (b j)
    have hrb_mem : r • b j ∈ N.map (Submodule.torsion R Q).mkQ := by
      rw [← hy, ← map_smul]; exact Submodule.mem_map_of_mem (hr_mem y)
    dsimp only [N] at hrb_mem; rw [Submodule.map_span, ← Set.range_comp] at hrb_mem
    have hmem_fn : ∀ w ∈ Submodule.span R
        (Set.range fun e : IProd ↦ (Submodule.torsion R Q).mkQ (J.mkQ (redMon d m hm_sum e))),
        φ w ∈ Submodule.span L gens := fun w hw ↦ by
      induction hw using Submodule.span_induction with
      | mem x hx => obtain ⟨e, rfl⟩ := hx; exact Submodule.subset_span ⟨e, rfl⟩
      | zero => simp
      | add _ _ _ _ hx₁ hx₂ => rw [map_add]; exact add_mem hx₁ hx₂
      | smul a _ _ hx => rw [map_smul, Algebra.smul_def]; exact Submodule.smul_mem _ _ hx
    exact hmem_fn _ hrb_mem
  let finGens : Finset (Fin rk → L) :=
    Finset.univ.image fun e : IProd ↦ φ ((Submodule.torsion R Q).mkQ (J.mkQ (redMon d m hm_sum e)))
  have hfin_span : Submodule.span L (finGens : Set (Fin rk → L)) = ⊤ := by
    convert hspan_top using 2; ext v; simp [finGens, gens]
  calc rk = Module.finrank L (Fin rk → L) := (Module.finrank_fin_fun L).symm
    _ = Module.finrank L (Submodule.span L (finGens : Set (Fin rk → L))) := by
      rw [hfin_span, finrank_top]
    _ ≤ finGens.card := by simpa using finrank_span_le_card (R := L) (finGens : Set (Fin rk → L))
    _ ≤ Fintype.card IProd := Finset.card_image_le.trans (by simp)
    _ = ∏ i : Fin n, d i := by simp [IProd, Fintype.card_pi]

private noncomputable def mvPolyPolyEquiv (K : Type*) [CommRing K] (n : ℕ) :
    MvPolynomial (Fin n) (Polynomial K) ≃+* MvPolynomial (Fin (n + 1)) K :=
  let toHom : MvPolynomial (Fin n) (Polynomial K) →+* MvPolynomial (Fin (n + 1)) K :=
    eval₂Hom (Polynomial.eval₂RingHom C (X 0)) fun i : Fin n ↦ X i.succ
  let invHom : MvPolynomial (Fin (n + 1)) K →+* MvPolynomial (Fin n) (Polynomial K) :=
    eval₂Hom (C.comp Polynomial.C) (Fin.cases (C Polynomial.X) X)
  { toFun := toHom, invFun := invHom, map_mul' := toHom.map_mul, map_add' := toHom.map_add
    left_inv := fun p ↦ by
      have hC : ∀ q : Polynomial K, invHom (toHom (C q)) = C q := fun q ↦ by
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | monomial k a =>
          simp only [toHom, invHom, eval₂Hom_C, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_monomial, map_mul, map_pow, eval₂Hom_X', Fin.cases_zero,
            RingHom.comp_apply]
          rw [← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
      have hcomp : invHom.comp toHom = RingHom.id _ :=
        MvPolynomial.ringHom_ext (fun q ↦ hC q) fun i ↦ by simp [toHom, invHom]
      exact DFunLike.congr_fun hcomp p
    right_inv := fun p ↦ by
      have hC : ∀ a : K, toHom (invHom (C a)) = C a := fun a ↦ by simp [toHom, invHom]
      have hcomp : toHom.comp invHom = RingHom.id _ :=
        MvPolynomial.ringHom_ext (fun a ↦ hC a) fun j ↦ by
          cases j using Fin.cases <;> simp [toHom, invHom]
      exact DFunLike.congr_fun hcomp p }

@[simp] private theorem mvPolyPolyEquiv_C {K : Type*} [CommRing K] (n : ℕ) (q : Polynomial K) :
    mvPolyPolyEquiv K n (C q) = Polynomial.eval₂ C (X 0) q := by simp [mvPolyPolyEquiv]

@[simp] private theorem mvPolyPolyEquiv_X {K : Type*} [CommRing K] (n : ℕ) (i : Fin n) :
    mvPolyPolyEquiv K n (X i) = X i.succ := by simp [mvPolyPolyEquiv]

private theorem mvPolyPolyEquiv_map_C {K : Type*} [CommRing K] (n : ℕ)
    (f : MvPolynomial (Fin n) K) :
    mvPolyPolyEquiv K n (f.map Polynomial.C) = rename Fin.succ f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X f i hf => simp [hf]

private theorem eval_cons_zero_mvPolyPolyEquiv {K : Type*} [CommRing K] {n : ℕ}
    (p : Fin n → K) (g : MvPolynomial (Fin n) (Polynomial K)) :
    eval (Fin.cons 0 p) (mvPolyPolyEquiv K n g) = eval p (g.map (Polynomial.evalRingHom 0)) := by
  induction g using MvPolynomial.induction_on with
  | C q =>
    rw [mvPolyPolyEquiv_C, map_C, eval_C]
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp only [map_add, Polynomial.eval₂_add, h₁, h₂]
    | monomial k a => simp [Polynomial.eval₂_monomial]
  | add g₁ g₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X g i hg => simp [hg]

private noncomputable def evalZeroVar {K : Type*} [CommRing K] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (Fin.cases 0 X)

@[simp] private theorem evalZeroVar_rename_succ {K : Type*} [CommRing K] (n : ℕ)
    (g : MvPolynomial (Fin n) K) : evalZeroVar n (rename Fin.succ g) = g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [evalZeroVar]
  | add g₁ g₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X g i hg => simp [evalZeroVar] at hg ⊢; simp [hg]

private theorem eval_evalZeroVar {K : Type*} [CommRing K] {n : ℕ}
    (p : Fin n → K) (g : MvPolynomial (Fin (n + 1)) K) :
    eval p (evalZeroVar n g) = eval (Fin.cons 0 p) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [evalZeroVar]
  | add g₁ g₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul_X g j hj => cases j using Fin.cases with
    | zero => simp [evalZeroVar]
    | succ i => simp [evalZeroVar] at hj ⊢; simp [hj]

private theorem X_zero_dvd_of_evalZeroVar_eq_zero {K : Type*} [CommRing K] {n : ℕ}
    {g : MvPolynomial (Fin (n + 1)) K} (hg : evalZeroVar n g = 0) : X (0 : Fin (n + 1)) ∣ g := by
  let e := finSuccEquiv K n
  have hC : ∀ a : K, e (C a) = Polynomial.C (C a) := fun a ↦ by
    rw [← algebraMap_eq, AlgEquiv.commutes]; rfl
  have hev : ∀ q : MvPolynomial (Fin (n + 1)) K, Polynomial.eval 0 (e q) = evalZeroVar n q := by
    intro q; induction q using MvPolynomial.induction_on with
    | C a => rw [hC, Polynomial.eval_C]; simp [evalZeroVar]
    | add q₁ q₂ h₁ h₂ => simp only [map_add, Polynomial.eval_add, h₁, h₂]
    | mul_X q j hj => cases j using Fin.cases with
      | zero => rw [map_mul, Polynomial.eval_mul, hj, finSuccEquiv_X_zero, Polynomial.eval_X,
          mul_zero]; simp [evalZeroVar]
      | succ i => rw [map_mul, Polynomial.eval_mul, hj, finSuccEquiv_X_succ, Polynomial.eval_C,
          map_mul]; simp [evalZeroVar]
  obtain ⟨w, hw⟩ := Polynomial.dvd_iff_isRoot.mpr ((hev g).trans hg)
  rw [map_zero, sub_zero] at hw
  exact ⟨e.symm w,
    e.injective (by rw [map_mul, finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply, hw])⟩

private theorem eval_map_evalZero_eq_zero_of_mul_mem_slice {K : Type*} [Field K] {n : ℕ}
    {F : Fin n → MvPolynomial (Fin n) K} {d : Fin n → ℕ} (hd : ∀ i, (F i).totalDegree ≤ d i)
    {p : Fin n → K} (hp : IsIsolatedZero K F p) {q : Polynomial K} (hq : q ≠ 0)
    {P : MvPolynomial (Fin (n + 1)) (Polynomial K)}
    (hmem : C q * P ∈ Ideal.span (Set.range (homogHomotopy F d))) :
    eval (Fin.cons 1 p) (P.map (Polynomial.evalRingHom 0)) = 0 := by
  classical
  let dehom : MvPolynomial (Fin (n + 1)) (Polynomial K) →+* MvPolynomial (Fin (n + 1)) K :=
    (mvPolyPolyEquiv K n).toRingHom.comp (TauCeti.dehomogenize (R := Polynomial K) 0).toRingHom
  let H : Fin n → MvPolynomial (Fin (n + 1)) K := fun i ↦
    (1 - X 0) * rename Fin.succ (F i) + X 0 * (X i.succ ^ d i - 1)
  have hdehom_homotopy : ∀ i, dehom (homogHomotopy F d i) = H i := fun i ↦ by
    have hXsucc : TauCeti.dehomogenize (R := Polynomial K) 0 (X i.succ) = X i := by
      simp [TauCeti.dehomogenize_X]
    have hX0 : TauCeti.dehomogenize (R := Polynomial K) 0 (X (0 : Fin (n + 1))) = 1 := by
      simp [TauCeti.dehomogenize_X]
    simp only [dehom, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, homogHomotopy, map_add, map_mul, map_sub, map_pow, algHom_C, hX0, hXsucc,
      ← TauCeti.map_dehomogenize, dehomogenize_zero_projHomogenize (hd i), map_one,
      algebraMap_eq]
    change (1 - mvPolyPolyEquiv K n (C Polynomial.X)) *
        mvPolyPolyEquiv K n ((F i).map Polynomial.C) +
      mvPolyPolyEquiv K n (C Polynomial.X) * (mvPolyPolyEquiv K n (X i) ^ d i - 1 ^ d i) = H i
    rw [mvPolyPolyEquiv_map_C, mvPolyPolyEquiv_C, mvPolyPolyEquiv_X]
    simp [Polynomial.eval₂_X, H]
  have hmem' : mvPolyPolyEquiv K n (C q) * dehom P ∈ Ideal.span (Set.range H) := by
    have hmap := Ideal.mem_map_of_mem dehom hmem
    rw [Ideal.map_span, map_mul] at hmap
    have hCeq : dehom (C q) = mvPolyPolyEquiv K n (C q) := by simp [dehom]
    rw [hCeq] at hmap; convert hmap using 2; ext x; simp [Set.mem_image, hdehom_homotopy]
  let k := q.rootMultiplicity 0
  obtain ⟨u, hqu, hu_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq 0
  have hu0 : u.eval 0 ≠ 0 := fun hroot ↦
    hu_ndvd (Polynomial.dvd_iff_isRoot.mpr (by simpa using hroot))
  have hq_eq : mvPolyPolyEquiv K n (C q) = X 0 ^ k * mvPolyPolyEquiv K n (C u) := by
    rw [hqu]; simp [k]
  let Ptilde : MvPolynomial (Fin (n + 1)) K := dehom P
  have hev_eq : eval (Fin.cons 0 p) Ptilde =
      eval (Fin.cons 1 p) (P.map (Polynomial.evalRingHom 0)) := by
    dsimp [Ptilde, dehom]
    rw [eval_cons_zero_mvPolyPolyEquiv, TauCeti.map_dehomogenize, TauCeti.eval_dehomogenize,
      Fin.insertNth_zero']
  rw [← hev_eq]; by_contra hP0
  let B := MvPolynomial (Fin (n + 1)) K
  let M₀ : Ideal B := vanishingIdeal K {Fin.cons 0 p}
  have hM₀_max : M₀.IsMaximal := inferInstance
  have hM₀_prime : M₀.IsPrime := hM₀_max.isPrime
  have hH_le_M₀ : Ideal.span (Set.range H) ≤ M₀ := Ideal.span_le.mpr <| by
    rintro _ ⟨i, rfl⟩; rw [SetLike.mem_coe, mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
    simp [H, eval_rename, ((isIsolatedZero_iff K F p).mp hp).1 i]
  have hu_notMem : mvPolyPolyEquiv K n (C u) ∉ M₀ := by
    rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval, eval_cons_zero_mvPolyPolyEquiv, map_C,
      eval_C]; exact hu0
  have hP_notMem : Ptilde ∉ M₀ := by rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval]; exact hP0
  let L := Localization.AtPrime M₀
  let f : B →+* L := algebraMap B L
  let Iloc : Ideal L := (Ideal.span (Set.range H)).map f
  have hIloc_ne_top : Iloc ≠ ⊤ := fun htop ↦ by
    have hle : Iloc ≤ M₀.map f := Ideal.map_mono hH_le_M₀
    rw [htop, top_le_iff, Localization.AtPrime.map_eq_maximalIdeal] at hle
    exact (IsLocalRing.maximalIdeal.isMaximal L).ne_top hle
  obtain ⟨Q, hQ⟩ := Ideal.nonempty_minimalPrimes hIloc_ne_top
  have hQ_prime : Q.IsPrime := hQ.1.1
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing M₀.primeCompl _ inferInstance
  let gens : Finset L := Finset.univ.image (fun i ↦ f (H i))
  have hIloc_span : Iloc = Ideal.span (gens : Set L) := by
    dsimp only [Iloc]; rw [Ideal.map_span]; congr 1; ext x; simp [gens]
  have hQ_ht : Q.height ≤ n := by
    have hQ' : Q ∈ (Ideal.span (gens : Set L)).minimalPrimes := hIloc_span ▸ hQ
    exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hQ').trans
      (by exact_mod_cast Finset.card_image_le.trans (by simp))
  have huP_unit : IsUnit (f (mvPolyPolyEquiv K n (C u) * Ptilde)) :=
    IsLocalization.map_units L
      (⟨mvPolyPolyEquiv K n (C u) * Ptilde, hM₀_prime.mul_notMem hu_notMem hP_notMem⟩ :
        M₀.primeCompl)
  have hXk_mem : f (X 0) ^ k ∈ Iloc := by
    have hmul_mem : f (X 0 ^ k) * f (mvPolyPolyEquiv K n (C u) * Ptilde) ∈ Iloc := by
      rw [← map_mul, ← mul_assoc, ← hq_eq]; exact Ideal.mem_map_of_mem f hmem'
    have hmul_inv := Iloc.mul_mem_right (↑huP_unit.unit⁻¹) hmul_mem
    rw [mul_assoc, IsUnit.mul_val_inv, mul_one, map_pow] at hmul_inv; exact hmul_inv
  have hX0_mem_Q : f (X 0) ∈ Q := by
    rcases Nat.eq_zero_or_pos k with hk0 | _hk
    · rw [hk0, pow_zero] at hXk_mem
      exact absurd (eq_top_iff.mpr fun x _ ↦ by simpa using Q.mul_mem_left x (hQ.1.2 hXk_mem))
        hQ_prime.ne_top
    · exact hQ_prime.mem_of_pow_mem k (hQ.1.2 hXk_mem)
  let P' : Ideal B := Q.under B
  have hP'_prime : P'.IsPrime := Ideal.comap_isPrime f Q
  have hX0_P' : X 0 ∈ P' := hX0_mem_Q
  have hH_P' : Ideal.span (Set.range H) ≤ P' := Ideal.map_le_iff_le_comap.mp hQ.1.2
  have hP'_le_M₀ : P' ≤ M₀ := fun b hb ↦ by_contra fun hbM ↦
    hQ_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q hb
      (IsLocalization.map_units L (⟨b, hbM⟩ : M₀.primeCompl)))
  have h1mX0_notMem : 1 - X 0 ∉ P' := fun hmem_sub ↦ by
    have hM := hP'_le_M₀ hmem_sub
    rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval, map_sub, map_one, eval_X,
      Fin.cons_zero, sub_zero] at hM; exact one_ne_zero hM
  have hFi_P' : ∀ i : Fin n, rename Fin.succ (F i) ∈ P' := fun i ↦ by
    have hHi := hH_P' (Ideal.subset_span ⟨i, rfl⟩)
    have hmul_mem : (1 - X 0) * rename Fin.succ (F i) ∈ P' := by
      have hsub := P'.sub_mem hHi (P'.mul_mem_right (X i.succ ^ d i - 1) hX0_P')
      dsimp only [H] at hsub; rwa [add_sub_cancel_right] at hsub
    exact (hP'_prime.mem_or_mem hmul_mem).resolve_left h1mX0_notMem
  let Paff : Ideal (MvPolynomial (Fin n) K) := P'.comap (rename Fin.succ)
  have hPaff_prime : Paff.IsPrime := Ideal.comap_isPrime _ P'
  have hF_le_Paff : Ideal.span (Set.range F) ≤ Paff := Ideal.span_le.mpr <| by
    rintro _ ⟨i, rfl⟩; exact hFi_P' i
  have hPaff_le_mp : Paff ≤ vanishingIdeal K {p} := fun g hg ↦ by
    have hgM₀ := hP'_le_M₀ hg
    rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval] at hgM₀ ⊢; rwa [eval_rename] at hgM₀
  have hPaff_eq : Paff = vanishingIdeal K {p} :=
    le_antisymm hPaff_le_mp (((isIsolatedZero_iff K F p).mp hp).2.2 ⟨hPaff_prime, hF_le_Paff⟩
      hPaff_le_mp)
  have hM₀_le_P' : M₀ ≤ P' := fun g hg ↦ by
    have hpi_mem : evalZeroVar n g ∈ vanishingIdeal K {p} := by
      rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval, eval_evalZeroVar]
      exact (mem_vanishingIdeal_singleton_iff _ g).mp hg
    rw [← hPaff_eq] at hpi_mem
    obtain ⟨w, hw⟩ := X_zero_dvd_of_evalZeroVar_eq_zero
      (g := g - rename Fin.succ (evalZeroVar n g)) (by simp)
    have hsub_mem : g - rename Fin.succ (evalZeroVar n g) ∈ P' := by
      rw [hw]; exact P'.mul_mem_right w hX0_P'
    simpa using P'.add_mem hsub_mem hpi_mem
  have hht_contra : (n + 1 : ℕ∞) ≤ n := calc
    (n + 1 : ℕ∞) = M₀.height := by
      rw [MvPolynomial.height_eq_natCard_of_isMaximal, Nat.card_eq_fintype_card, Fintype.card_fin,
        Nat.cast_add, Nat.cast_one]
    _ = P'.height := by rw [le_antisymm hP'_le_M₀ hM₀_le_P']
    _ = Q.height := IsLocalization.height_under M₀.primeCompl Q
    _ ≤ n := hQ_ht
  norm_cast at hht_contra; omega

private theorem exists_homogeneous_eval_cons_one_eq {K : Type*} [Field K] {n m : ℕ}
    (S : Finset (Fin n → K)) (hm : S.card ≤ m) (f : S → K) :
    ∃ P : homogeneousSubmodule (Fin (n + 1)) K m,
      ∀ (p : Fin n → K) (hp : p ∈ S), eval (Fin.cons 1 p) P.1 = f ⟨p, hp⟩ := by
  classical
  have hbase : ∀ (p : Fin n → K), p ∈ S →
      ∃ P : homogeneousSubmodule (Fin (n + 1)) K m,
        eval (Fin.cons 1 p) P.1 = 1 ∧ ∀ q ∈ S, q ≠ p → eval (Fin.cons 1 q) P.1 = 0 := fun p hp ↦ by
    have hsep : ∀ q : Fin n → K, q ≠ p → ∃ i : Fin n, p i - q i ≠ 0 := fun q hqp ↦ by
      by_contra! h; apply hqp; ext i; exact (sub_eq_zero.mp (h i)).symm
    choose iq hiq using hsep
    let fac (q : Fin n → K) (hq : q ≠ p) : MvPolynomial (Fin (n + 1)) K :=
      C (p (iq q hq) - q (iq q hq))⁻¹ * (X (iq q hq).succ - C (q (iq q hq)) * X 0)
    have hfac_hom : ∀ q ∈ (S.erase p).attach,
        (fac q.1 (Finset.mem_erase.mp q.2).1).IsHomogeneous 1 := fun q _ ↦
      ((isHomogeneous_X K _).sub ((isHomogeneous_X K _).C_mul _)).C_mul _
    have hcard_erase : (S.erase p).card ≤ m := ((Finset.card_erase_lt_of_mem hp).le).trans hm
    let Ppoly : MvPolynomial (Fin (n + 1)) K :=
      X 0 ^ (m - (S.erase p).card) * ∏ q ∈ (S.erase p).attach, fac q.1 (Finset.mem_erase.mp q.2).1
    refine ⟨⟨Ppoly, (mem_homogeneousSubmodule m _).mpr ?_⟩, ?_, ?_⟩
    · have h1 := isHomogeneous_X_pow (R := K) (0 : Fin (n + 1)) (m - (S.erase p).card)
      have h2 := IsHomogeneous.prod (S.erase p).attach
        (fun q ↦ fac q.1 (Finset.mem_erase.mp q.2).1) (fun _ ↦ 1) hfac_hom
      simpa [Finset.sum_const, smul_eq_mul, Nat.sub_add_cancel hcard_erase] using h1.mul h2
    · simp only [Ppoly, eval_mul, eval_pow, eval_X, Fin.cons_zero, one_pow, one_mul, eval_prod]
      refine Finset.prod_eq_one fun q _ ↦ ?_
      have hne := (Finset.mem_erase.mp q.2).1
      simp only [fac, eval_mul, eval_C, map_sub, eval_X, Fin.cons_succ, Fin.cons_zero, mul_one]
      exact inv_mul_cancel₀ (hiq q.1 hne)
    · intro q hqS hqp
      simp only [Ppoly, eval_mul, eval_pow, eval_X, Fin.cons_zero, one_pow, one_mul, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_attach _ ⟨q, Finset.mem_erase.mpr ⟨hqp, hqS⟩⟩)
        (by simp [fac])
  choose Pp hPp_self hPp_ne using hbase
  let Psum : homogeneousSubmodule (Fin (n + 1)) K m := ∑ p : S, f p • Pp p.1 p.2
  refine ⟨Psum, fun p hp ↦ ?_⟩
  have hPsum_coe : (Psum : MvPolynomial (Fin (n + 1)) K) =
      ∑ q : S, C (f q) * (Pp q.1 q.2).1 := by simp [Psum, smul_eq_C_mul]
  rw [hPsum_coe, map_sum, Finset.sum_eq_single ⟨p, hp⟩]
  · simp [hPp_self p hp]
  · intro q _ hqp; simp [hPp_ne q.1 q.2 p hp (fun h ↦ hqp (Subtype.ext h.symm))]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma card_le_of_ker_le_surjective {K H : Type*} [Field K] [AddCommMonoid H] [Module K H]
    {rk : ℕ} (S : Type*) [Fintype S]
    (ψq : H →ₗ[K] (Fin rk → K)) (Φeval : H →ₗ[K] (S → K))
    (hψq : Function.Surjective ψq) (hΦ : Function.Surjective Φeval)
    (heq : ∀ x y : H, ψq x = ψq y → Φeval x = Φeval y) :
    Fintype.card S ≤ rk := by
  let g : (Fin rk → K) →ₗ[K] (S → K) :=
    { toFun := fun v ↦ Φeval (hψq v).choose
      map_add' := fun v w ↦ by
        rw [← map_add]
        exact heq _ _ (by
          rw [map_add, (hψq v).choose_spec, (hψq w).choose_spec, (hψq (v + w)).choose_spec])
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, ← map_smul]
        exact heq _ _ (by rw [map_smul, (hψq v).choose_spec, (hψq (c • v)).choose_spec]) }
  have hsurj : Function.Surjective g := fun w ↦ by
    obtain ⟨P, rfl⟩ := hΦ w
    exact ⟨ψq P, heq _ _ (hψq (ψq P)).choose_spec⟩
  calc Fintype.card S = Module.finrank K (S → K) := (Module.finrank_fintype_fun_eq_card K).symm
    _ ≤ Module.finrank K (Fin rk → K) := LinearMap.finrank_le_finrank_of_surjective hsurj
    _ = rk := Module.finrank_fin_fun K

/-- **Affine Bézout's Theorem (arbitrary field)**: for any field `K`, any polynomial system
`F : Fin n → MvPolynomial (Fin n) K` with `(F i).totalDegree ≤ d i`, and any finite set `S`
of isolated zeros of `F`, the cardinality of `S` is bounded above by `∏ i, d i`. -/
theorem card_le_prod_totalDegree_of_isIsolatedZero {K : Type*} [Field K] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ)
    (hd : ∀ i, (F i).totalDegree ≤ d i)
    (S : Finset (Fin n → K)) (hS : ∀ p ∈ S, IsIsolatedZero K F p) :
    S.card ≤ ∏ i : Fin n, d i := by
  classical
  by_cases h0 : ∃ i : Fin n, d i = 0
  · obtain ⟨i₀, hi₀⟩ := h0; exact card_le_prod_of_exists_degree_zero F d hd S hS hi₀
  · have hd1 : ∀ i, 1 ≤ d i := fun i ↦ Nat.pos_of_ne_zero fun h ↦ h0 ⟨i, h⟩
    let m : ℕ := S.card + ∑ i : Fin n, d i
    have hm_sum : ∑ i : Fin n, d i ≤ m := Nat.le_add_left _ _
    have hm : ∀ i, d i ≤ m := fun i ↦
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j)) (Finset.mem_univ i)).trans hm_sum
    let R := Polynomial K
    let H := homogeneousSubmodule (Fin (n + 1)) R m
    let J := sliceSubmodule F d m hm
    let Q := polyHomQuot J
    let Qtf := Q ⧸ Submodule.torsion R Q
    obtain ⟨rk, b, hrk⟩ := rank_quotient_torsion_le_prod F d hd1 m hm_sum
    let qMap : H →ₗ[K] Qtf := ((Submodule.torsion R Q).mkQ.comp J.mkQ).restrictScalars K
    have hqMap_surj : Function.Surjective qMap :=
      (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective J)
    let ψ : Qtf →ₗ[K] (Fin rk → K) :=
      { toFun := fun y j ↦ (b.repr y j).eval 0
        map_add' := fun y₁ y₂ ↦ by
          ext j; rw [map_add, Finsupp.coe_add, Pi.add_apply, Polynomial.eval_add]; rfl
        map_smul' := fun c y ↦ by
          ext j; change (b.repr (c • y) j).eval 0 = _
          rw [← IsScalarTower.algebraMap_smul R c y, map_smul, Finsupp.coe_smul, Pi.smul_apply,
            smul_eq_mul, Polynomial.algebraMap_eq, Polynomial.eval_mul, Polynomial.eval_C]; rfl }
    have hψ_surj : Function.Surjective ψ := fun v ↦ by
      refine ⟨∑ j : Fin rk, Polynomial.C (v j) • b j, ?_⟩
      ext j; change (b.repr (∑ k : Fin rk, Polynomial.C (v k) • b k) j).eval 0 = v j
      rw [map_sum]; simp [Finsupp.single_apply]
    let Φeval : H →ₗ[K] (S → K) :=
      { toFun := fun P p ↦ eval (Fin.cons 1 p.1) (P.1.map (Polynomial.evalRingHom 0))
        map_add' := fun P₁ P₂ ↦ by
          ext ⟨p, hp⟩; change eval (Fin.cons 1 p) ((P₁.1 + P₂.1).map (Polynomial.evalRingHom 0)) = _
          rw [map_add, map_add]; rfl
        map_smul' := fun c P ↦ by
          ext ⟨p, hp⟩; change eval (Fin.cons 1 p) (((c • P).1).map (Polynomial.evalRingHom 0)) = _
          rw [← IsScalarTower.algebraMap_smul R c P, SetLike.val_smul, smul_eq_C_mul, map_mul,
            map_C, Polynomial.algebraMap_eq, Polynomial.coe_evalRingHom, Polynomial.eval_C,
            map_mul, eval_C]; rfl }
    have hΦeval_surj : Function.Surjective Φeval := fun v ↦ by
      obtain ⟨P₀, hP₀⟩ := exists_homogeneous_eval_cons_one_eq S (Nat.le_add_right _ _) v
      let P : H := ⟨P₀.1.map Polynomial.C,
        (mem_homogeneousSubmodule m _).mpr (((mem_homogeneousSubmodule m _).mp P₀.2).map _)⟩
      refine ⟨P, ?_⟩; ext ⟨p, hp⟩
      have hmap : P.1.map (Polynomial.evalRingHom 0) = P₀.1 := by
        dsimp [P]; rw [map_map]
        have hcomp : (Polynomial.evalRingHom (0 : K)).comp Polynomial.C = RingHom.id K := by
          ext c; simp
        rw [hcomp, map_id]
      change eval (Fin.cons 1 p) (P.1.map (Polynomial.evalRingHom 0)) = v ⟨p, hp⟩
      rw [hmap, hP₀ p hp]
    have hker : LinearMap.ker (ψ.comp qMap) ≤ LinearMap.ker Φeval := fun P hP ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply] at hP
      have hdvd : ∀ j : Fin rk, Polynomial.X ∣ b.repr (qMap P) j := fun j ↦ by
        have hroot := Polynomial.dvd_iff_isRoot.mpr (by simpa [ψ] using congrFun hP j)
        rwa [Polynomial.C_0, sub_zero] at hroot
      choose c hc using hdvd
      let y : Qtf := ∑ j : Fin rk, c j • b j
      have hq_eq : qMap P = (Polynomial.X : R) • y := by
        refine b.repr.injective ?_; ext j
        rw [hc j, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        congr 1
        dsimp only [y]
        rw [map_sum]
        simp [Module.Basis.repr_self, Finsupp.single_apply]
      obtain ⟨P₁, hP₁⟩ := hqMap_surj y
      have hdiff_zero : (Submodule.torsion R Q).mkQ (J.mkQ (P - (Polynomial.X : R) • P₁)) = 0 := by
        have h1 : (Submodule.torsion R Q).mkQ (J.mkQ P) =
            (Polynomial.X : R) • (Submodule.torsion R Q).mkQ (J.mkQ P₁) := by
          change qMap P = (Polynomial.X : R) • qMap P₁; rw [hq_eq, hP₁]
        rw [map_sub, map_sub, map_smul, map_smul, h1, sub_self]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hdiff_zero
      rw [Submodule.mem_torsion_iff] at hdiff_zero
      obtain ⟨⟨q, hqnzd⟩, hq_smul⟩ := hdiff_zero
      have hq_ne : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hqnzd
      rw [Submonoid.smul_def, ← map_smul] at hq_smul
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq_smul
      have hq_span : C q * (P.1 - ((Polynomial.X : R) • P₁).1) ∈
          Ideal.span (Set.range (homogHomotopy F d)) := by
        rw [← smul_eq_C_mul]
        have hJ_le : ∀ x ∈ J, (x : MvPolynomial (Fin (n + 1)) R) ∈
            Ideal.span (Set.range (homogHomotopy F d)) := fun x hx ↦ by
          induction hx using Submodule.span_induction with
          | mem _ h =>
            obtain ⟨⟨i, M⟩, rfl⟩ := h; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
          | zero => exact (Ideal.span _).zero_mem
          | add _ _ _ _ h₁ h₂ => exact Ideal.add_mem _ h₁ h₂
          | smul a _ _ h₁ =>
            rw [SetLike.val_smul, smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ h₁
        exact hJ_le _ hq_smul
      rw [LinearMap.mem_ker]; funext ⟨p, hpS⟩
      have hev0 := eval_map_evalZero_eq_zero_of_mul_mem_slice hd (hS p hpS) hq_ne hq_span
      have hX_zero : (((Polynomial.X : R) • P₁).1).map (Polynomial.evalRingHom 0) = 0 := by
        rw [SetLike.val_smul, smul_eq_C_mul]; simp
      change eval (Fin.cons 1 p) (P.1.map (Polynomial.evalRingHom 0)) = 0
      rw [map_sub, hX_zero, sub_zero] at hev0; exact hev0
    have heq : ∀ x y : H, (ψ.comp qMap) x = (ψ.comp qMap) y → Φeval x = Φeval y :=
      fun x y hxy ↦ sub_eq_zero.mp (by
        rw [← map_sub]; exact hker (by rw [LinearMap.mem_ker, map_sub, hxy, sub_self]))
    calc S.card = Fintype.card S := (Fintype.card_coe S).symm
      _ ≤ rk := card_le_of_ker_le_surjective S (ψ.comp qMap) Φeval
          (hψ_surj.comp hqMap_surj) hΦeval_surj heq
      _ ≤ ∏ i : Fin n, d i := hrk

/-- **Affine Bézout's Theorem (algebraically closed field)**: over an algebraically closed field
`K`, any finite common zero locus of `F : Fin n → MvPolynomial (Fin n) K` with
`(F i).totalDegree ≤ d i` has cardinality at most `∏ i, d i`. -/
theorem ncard_zeroLocus_le_prod_of_finite {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ) (hd : ∀ i, (F i).totalDegree ≤ d i)
    (hfin : {x : Fin n → K | ∀ i, eval x (F i) = 0}.Finite) :
    {x : Fin n → K | ∀ i, eval x (F i) = 0}.ncard ≤ ∏ i : Fin n, d i := by
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact card_le_prod_totalDegree_of_isIsolatedZero F d hd hfin.toFinset fun p hp ↦
    isIsolatedZero_of_finite_zeroLocus hfin ((Set.Finite.mem_toFinset hfin).mp hp)

end AffineBezout

section Homotopy

/-- The total-degree start system `G_i(X) = X_i^{d_i} - a_i` for degrees `d : Fin n → ℕ` and
target constants `a : Fin n → K`. -/
noncomputable def totalDegreeStartSystem {K : Type*} [CommRing K] {n : ℕ}
    (d : Fin n → ℕ) (a : Fin n → K) : Fin n → MvPolynomial (Fin n) K :=
  fun i ↦ X i ^ d i - C (a i)

/-- Componentwise evaluation of `totalDegreeStartSystem d a` at index `i`. -/
@[simp, grind =] theorem totalDegreeStartSystem_apply {K : Type*} [CommRing K] {n : ℕ}
    (d : Fin n → ℕ) (a : Fin n → K) (i : Fin n) :
    totalDegreeStartSystem d a i = X i ^ d i - C (a i) := by rw [totalDegreeStartSystem]

/-- Definitional unfolding of `totalDegreeStartSystem`. -/
theorem totalDegreeStartSystem_def {K : Type*} [CommRing K] {n : ℕ}
    (d : Fin n → ℕ) (a : Fin n → K) :
    totalDegreeStartSystem d a = fun i ↦ X i ^ d i - C (a i) := by
  funext i; exact totalDegreeStartSystem_apply d a i

/-- Evaluation of `totalDegreeStartSystem d a i` at a point `x`. -/
theorem eval_totalDegreeStartSystem {K : Type*} [CommRing K] {n : ℕ}
    (d : Fin n → ℕ) (a x : Fin n → K) (i : Fin n) :
    eval x (totalDegreeStartSystem d a i) = x i ^ d i - a i := by
  simp [totalDegreeStartSystem_apply]

/-- A point `x` lies in the zero locus of `totalDegreeStartSystem d a` if and only if
`x i ^ d i = a i` for every `i`. -/
theorem mem_zeroLocus_totalDegreeStartSystem_iff {K : Type*} [CommRing K] {n : ℕ}
    (d : Fin n → ℕ) (a x : Fin n → K) :
    (∀ i, eval x (totalDegreeStartSystem d a i) = 0) ↔ ∀ i, x i ^ d i = a i := by
  simp [sub_eq_zero]

/-- Each polynomial in `totalDegreeStartSystem d a` has total degree at most `d i`. -/
theorem totalDegree_totalDegreeStartSystem_le {K : Type*} [CommRing K] {n : ℕ}
    (d : Fin n → ℕ) (a : Fin n → K) (i : Fin n) :
    (totalDegreeStartSystem d a i).totalDegree ≤ d i := by
  rw [totalDegreeStartSystem_apply]
  refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [totalDegree_C]; exact Nat.zero_le _))
  refine (totalDegree_pow _ _).trans ?_
  have hX : (X (R := K) i).totalDegree ≤ 1 := by
    rw [← pow_one (X (R := K) i), X_pow_eq_monomial]
    exact (totalDegree_monomial_le _ _).trans (by simp)
  simpa using Nat.mul_le_mul_left (d i) hX

/-- When `1 ≤ d i` for all `i`, the total-degree start system `X_i^{d_i} - a_i` has finitely many
zeros over any field `K`. -/
theorem finite_zeroLocus_totalDegreeStartSystem {K : Type*} [Field K] {n : ℕ}
    (d : Fin n → ℕ) (a : Fin n → K) (hd : ∀ i, 1 ≤ d i) :
    {x : Fin n → K | ∀ i, eval x (totalDegreeStartSystem d a i) = 0}.Finite := by
  classical
  let P : Fin n → Polynomial K := fun i ↦ Polynomial.X ^ d i - Polynomial.C (a i)
  have hP_ne : ∀ i, P i ≠ 0 := fun i h0 ↦ by
    have hdeg := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
    exact absurd (hd i) (by omega)
  have hsub : {x : Fin n → K | ∀ i, eval x (totalDegreeStartSystem d a i) = 0} ⊆
      Set.univ.pi fun i ↦ ((P i).roots.toFinset : Set K) := fun x hx i _ ↦ by
    have hxi := (mem_zeroLocus_totalDegreeStartSystem_iff d a x).mp hx i
    rw [SetLike.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hP_ne i),
      Polynomial.IsRoot.def]
    simpa [P, sub_eq_zero] using hxi
  exact (Set.Finite.pi fun i ↦ ((P i).roots.toFinset.finite_toSet)).subset hsub

/-- Over an algebraically closed field `K`, if `1 ≤ d i`, `a i ≠ 0`, and `(d i : K) ≠ 0` for all
`i`, then the total-degree start system `X_i^{d_i} - a_i` has a finite zero locus of exact
cardinality `∏ i, d i`. -/
theorem ncard_zeroLocus_totalDegreeStartSystem {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (d : Fin n → ℕ) (a : Fin n → K)
    (hd : ∀ i, 1 ≤ d i) (ha : ∀ i, a i ≠ 0) (hdchar : ∀ i, (d i : K) ≠ 0) :
    {x : Fin n → K | ∀ i, eval x (totalDegreeStartSystem d a i) = 0}.Finite ∧
      {x : Fin n → K | ∀ i, eval x (totalDegreeStartSystem d a i) = 0}.ncard =
        ∏ i : Fin n, d i := by
  classical
  have hfin := finite_zeroLocus_totalDegreeStartSystem d a hd
  refine ⟨hfin, ?_⟩
  let P : Fin n → Polynomial K := fun i ↦ Polynomial.X ^ d i - Polynomial.C (a i)
  have hP_ne : ∀ i, P i ≠ 0 := fun i h0 ↦ by
    have hdeg := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
    exact absurd (hd i) (by omega)
  have hcard_i : ∀ i : Fin n, (P i).roots.toFinset.card = d i := fun i ↦ by
    have hsep : (P i).Separable := Polynomial.separable_X_pow_sub_C (a i) (hdchar i) (ha i)
    have hsplit : (P i).Splits := IsAlgClosed.splits (P i)
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← hsplit.natDegree_eq_card_roots, Polynomial.natDegree_X_pow_sub_C]
  let equiv : hfin.toFinset ≃ Π i : Fin n, (P i).roots.toFinset :=
    { toFun := fun x i ↦ ⟨x.1 i, by
        have hx := (Set.Finite.mem_toFinset hfin).mp x.2
        have hxi := (mem_zeroLocus_totalDegreeStartSystem_iff d a x.1).mp hx i
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP_ne i), Polynomial.IsRoot.def]
        simpa [P, sub_eq_zero] using hxi⟩
      invFun := fun y ↦ ⟨fun i ↦ (y i).1, (Set.Finite.mem_toFinset hfin).mpr <|
        (mem_zeroLocus_totalDegreeStartSystem_iff d a _).mpr fun i ↦ by
          have hyi := (y i).2
          rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP_ne i), Polynomial.IsRoot.def] at hyi
          simpa [P, sub_eq_zero] using hyi⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Set.ncard_eq_toFinset_card _ hfin, ← Fintype.card_coe, Fintype.card_congr equiv,
    Fintype.card_pi]
  simp [hcard_i]

/-- Characteristic-zero specialization of `ncard_zeroLocus_totalDegreeStartSystem`. -/
theorem ncard_zeroLocus_totalDegreeStartSystem_of_charZero {K : Type*} [Field K]
    [IsAlgClosed K] [CharZero K] {n : ℕ} (d : Fin n → ℕ) (a : Fin n → K)
    (hd : ∀ i, 1 ≤ d i) (ha : ∀ i, a i ≠ 0) :
    {x : Fin n → K | ∀ i, eval x (totalDegreeStartSystem d a i) = 0}.Finite ∧
      {x : Fin n → K | ∀ i, eval x (totalDegreeStartSystem d a i) = 0}.ncard =
        ∏ i : Fin n, d i :=
  ncard_zeroLocus_totalDegreeStartSystem d a hd ha fun i ↦
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hd i))

/-- The linear polynomial homotopy `H(X, t) = (1 - t) • F(X) + (γ * t) • G(X)` between a target
system `F` at `t = 0` and a start system `G` scaled by `γ` at `t = 1`. -/
noncomputable def linearHomotopy {K : Type*} [CommRing K] {n : ℕ}
    (F G : Fin n → MvPolynomial (Fin n) K) (γ t : K) : Fin n → MvPolynomial (Fin n) K :=
  fun i ↦ C (1 - t) * F i + C (γ * t) * G i

/-- Componentwise evaluation of `linearHomotopy F G γ t` at index `i`. -/
@[simp, grind =] theorem linearHomotopy_apply {K : Type*} [CommRing K] {n : ℕ}
    (F G : Fin n → MvPolynomial (Fin n) K) (γ t : K) (i : Fin n) :
    linearHomotopy F G γ t i = C (1 - t) * F i + C (γ * t) * G i := by rw [linearHomotopy]

/-- Definitional unfolding of `linearHomotopy`. -/
theorem linearHomotopy_def {K : Type*} [CommRing K] {n : ℕ}
    (F G : Fin n → MvPolynomial (Fin n) K) (γ t : K) :
    linearHomotopy F G γ t = fun i ↦ C (1 - t) * F i + C (γ * t) * G i := by
  funext i; exact linearHomotopy_apply F G γ t i

/-- Evaluation of `linearHomotopy F G γ t i` at a point `x`. -/
theorem eval_linearHomotopy {K : Type*} [CommRing K] {n : ℕ}
    (F G : Fin n → MvPolynomial (Fin n) K) (γ t : K) (x : Fin n → K) (i : Fin n) :
    eval x (linearHomotopy F G γ t i) = (1 - t) * eval x (F i) + γ * t * eval x (G i) := by
  simp [linearHomotopy_apply]

/-- At `t = 0`, `linearHomotopy F G γ 0` evaluates to `eval x (F i)`. -/
theorem eval_linearHomotopy_zero {K : Type*} [CommRing K] {n : ℕ}
    (F G : Fin n → MvPolynomial (Fin n) K) (γ : K) (x : Fin n → K) (i : Fin n) :
    eval x (linearHomotopy F G γ 0 i) = eval x (F i) := by simp

/-- At `t = 1`, `linearHomotopy F G γ 1` evaluates to `γ * eval x (G i)`. -/
theorem eval_linearHomotopy_one {K : Type*} [CommRing K] {n : ℕ}
    (F G : Fin n → MvPolynomial (Fin n) K) (γ : K) (x : Fin n → K) (i : Fin n) :
    eval x (linearHomotopy F G γ 1 i) = γ * eval x (G i) := by simp

/-- A point is a zero of `linearHomotopy F G γ 0` if and only if it is a zero of `F`. -/
theorem mem_zeroLocus_linearHomotopy_zero_iff {K : Type*} [CommRing K] {n : ℕ}
    (F G : Fin n → MvPolynomial (Fin n) K) (γ : K) (x : Fin n → K) :
    (∀ i, eval x (linearHomotopy F G γ 0 i) = 0) ↔ ∀ i, eval x (F i) = 0 := by
  simp

/-- When `γ ≠ 0` in a domain (or field), a point is a zero of `linearHomotopy F G γ 1` if and
only if it is a zero of `G`. -/
theorem mem_zeroLocus_linearHomotopy_one_iff {K : Type*} [CommRing K] [NoZeroDivisors K] {n : ℕ}
    (F G : Fin n → MvPolynomial (Fin n) K) {γ : K} (hγ : γ ≠ 0) (x : Fin n → K) :
    (∀ i, eval x (linearHomotopy F G γ 1 i) = 0) ↔ ∀ i, eval x (G i) = 0 := by
  simp [hγ]

/-- If `(F i).totalDegree ≤ d i` and `(G i).totalDegree ≤ d i`, then the linear homotopy
`linearHomotopy F G γ t` has total degree at most `d i` for every parameter `t`. -/
theorem totalDegree_linearHomotopy_le {K : Type*} [CommRing K] {n : ℕ}
    (F G : Fin n → MvPolynomial (Fin n) K) (d : Fin n → ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ d i) (hG : ∀ i, (G i).totalDegree ≤ d i)
    (γ t : K) (i : Fin n) :
    (linearHomotopy F G γ t i).totalDegree ≤ d i := by
  rw [linearHomotopy_apply]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [← smul_eq_C_mul]; exact (totalDegree_smul_le _ _).trans (hF i)
  · rw [← smul_eq_C_mul]; exact (totalDegree_smul_le _ _).trans (hG i)

end Homotopy

section Witnesses

/-- Over `ℂ`, the quadratic system `(X 0 ^ 2 - 1, X 1 ^ 2 - 1)` achieves the exact Bézout bound
`2 * 2 = 4` with four isolated common zeros. -/
theorem exists_bezout_sharpness_witness_complex :
    ∃ (F : Fin 2 → MvPolynomial (Fin 2) ℂ) (d : Fin 2 → ℕ),
      F = ![X 0 ^ 2 - 1, X 1 ^ 2 - 1] ∧
      (∀ i, (F i).totalDegree ≤ d i) ∧
      {x : Fin 2 → ℂ | ∀ i, eval x (F i) = 0}.Finite ∧
      {x : Fin 2 → ℂ | ∀ i, eval x (F i) = 0}.ncard = ∏ i, d i ∧
      ∏ i, d i = 4 ∧
      (∀ x, (∀ i, eval x (F i) = 0) → IsIsolatedZero ℂ F x) := by
  let d : Fin 2 → ℕ := fun _ ↦ 2
  let a : Fin 2 → ℂ := fun _ ↦ 1
  let F : Fin 2 → MvPolynomial (Fin 2) ℂ := totalDegreeStartSystem d a
  have hFeq : F = ![X 0 ^ 2 - 1, X 1 ^ 2 - 1] := by
    ext i; fin_cases i <;> simp [F, totalDegreeStartSystem_apply, d, a]
  have hcount := ncard_zeroLocus_totalDegreeStartSystem_of_charZero d a
    (fun _ ↦ by norm_num) (fun _ ↦ one_ne_zero)
  refine ⟨F, d, hFeq, fun i ↦ totalDegree_totalDegreeStartSystem_le d a i,
    hcount.1, hcount.2, by norm_num [d], fun x hx ↦ isIsolatedZero_of_finite_zeroLocus hcount.1 hx⟩

/-- Over `ℂ`, the system `(X 0 * (X 1 - 1), X 0 * (X 1 - 2))` has an infinite zero locus
`{0} × ℂ` and zero isolated solutions, showing that the isolation / finiteness hypothesis in
affine Bézout's theorem is sharp. -/
theorem exists_infinite_zeroLocus_of_nonisolated :
    ∃ F : Fin 2 → MvPolynomial (Fin 2) ℂ,
      F = ![X 0 * (X 1 - 1), X 0 * (X 1 - 2)] ∧
      {x : Fin 2 → ℂ | ∀ i, eval x (F i) = 0}.Infinite ∧
      (∀ p : Fin 2 → ℂ, ¬ IsIsolatedZero ℂ F p) := by
  let F : Fin 2 → MvPolynomial (Fin 2) ℂ := ![X 0 * (X 1 - 1), X 0 * (X 1 - 2)]
  refine ⟨F, rfl, ?_, ?_⟩
  · have hinj : Function.Injective (fun y : ℂ ↦ ![0, y]) := fun y₁ y₂ h ↦ by
      simpa using congrFun h 1
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨y, rfl⟩ i; fin_cases i <;> simp [F]
  · intro p hp
    have h0 := ((isIsolatedZero_iff ℂ F p).mp hp).1
    have hmin := ((isIsolatedZero_iff ℂ F p).mp hp).2
    have hp0 : p 0 = 0 := by
      have h00 : p 0 * (p 1 - 1) = 0 := by simpa [F] using h0 0
      have h01 : p 0 * (p 1 - 2) = 0 := by simpa [F] using h0 1
      linear_combination h00 - h01
    let Q : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {X 0}
    have hQ_eq_ker : Q = RingHom.ker (evalZeroVar (K := ℂ) 1).toRingHom := by
      refine le_antisymm (Ideal.span_le.mpr ?_) fun g hg ↦ ?_
      · rintro _ rfl; simp [evalZeroVar]
      · rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hg
        obtain ⟨w, hw⟩ := X_zero_dvd_of_evalZeroVar_eq_zero hg
        rw [hw]; exact Ideal.mul_mem_right w _ (Ideal.subset_span rfl)
    have hQ_prime : Q.IsPrime := hQ_eq_ker ▸ RingHom.ker_isPrime _
    have hFQ : Ideal.span (Set.range F) ≤ Q := Ideal.span_le.mpr <| by
      rintro _ ⟨i, rfl⟩; fin_cases i <;> exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have hQ_le_mp : Q ≤ vanishingIdeal ℂ {p} := Ideal.span_le.mpr <| by
      rintro _ rfl
      rw [SetLike.mem_coe, mem_vanishingIdeal_singleton_iff, aeval_eq_eval, eval_X, hp0]
    have hmp_le_Q := hmin.2 ⟨hQ_prime, hFQ⟩ hQ_le_mp
    have hX1_mem : X 1 - C (p 1) ∈ vanishingIdeal ℂ {p} := by
      rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval, map_sub, eval_X, eval_C, sub_self]
    have hX1_Q := hmp_le_Q hX1_mem
    rw [hQ_eq_ker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hX1_Q
    have hev := congrArg (eval ![p 1 + 1]) hX1_Q
    have hev_left : eval ![p 1 + 1] (evalZeroVar 1 (X 1 - C (p 1))) = 1 := by
      rw [eval_evalZeroVar]; simp
    rw [hev_left, map_zero] at hev; exact one_ne_zero hev

end Witnesses

end PaperLib.AlgebraicGeometry.AffineSpace
