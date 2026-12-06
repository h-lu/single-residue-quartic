module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Multihomogeneous Polynomial Systems, Group Degrees, and Chow Bézout Bounds

This module develops the algebraic and topological foundations of multidegree-bounded polynomial
systems on products of affine spaces under standard Lean axioms. Variables are partitioned into
finite groups indexed by `κ` of sizes `r : κ → ℕ` via the dependent sum `Σ l : κ, Fin (r l)`. For a
system `F : ι → MvPolynomial (Σ l : κ, Fin (r l)) K`, we formalize partial group degrees,
multidegree upper bounds, isolated solutions in a topological ring `K`, and the multihomogeneous
Chow polynomial and Bézout bound `[∏ l, Y_l^{r_l}] ∏ j, (∑ l, d_{j,l} Y_l)`. We also prove
monotonicity, reindexing invariance, linear-factor reduction, the unconditional univariate complex
Bézout bound, and three sharpness counterexamples showing that solution isolation, squareness of
the system, and algebraic closure of the ground field are each indispensable.

## Main definitions

* `PaperLib.AlgebraicGeometry.groupDegree`: the partial degree of a polynomial
  `p : MvPolynomial (Σ l : κ, Fin (r l)) R` in variable group `l : κ`.
* `PaperLib.AlgebraicGeometry.IsMultidegreeBounded`: predicate asserting that every group degree
  `groupDegree l p` is bounded above by `d l`.
* `PaperLib.AlgebraicGeometry.IsIsolatedZero`: predicate asserting that `z : σ → K` is a common
  zero of `F : ι → MvPolynomial σ K` isolated in the product topology on `σ → K`.
* `PaperLib.AlgebraicGeometry.multihomogChowPoly`: the formal Chow product
  `∏ j : ι, ∑ l : κ, C (d j l) * X l` in `MvPolynomial κ ℕ`.
* `PaperLib.AlgebraicGeometry.multihomogTargetExp`: the target multi-exponent `l ↦ r l` in `κ →₀ ℕ`.
* `PaperLib.AlgebraicGeometry.multihomogBezoutBound`: the multihomogeneous Bézout coefficient
  `[∏ l, Y_l^{r_l}] ∏ j, (∑ l, d_{j,l} Y_l)`.

## Main results

* `PaperLib.AlgebraicGeometry.multihomogBezoutBound_mono`: monotonicity of the multihomogeneous
  Bézout bound with respect to degree bounds `d₁ ≤ d₂`.
* `PaperLib.AlgebraicGeometry.coeff_X_mul_add_single`,
  `PaperLib.AlgebraicGeometry.multihomogBezoutBound_option_single`: linear-factor reduction
  stripping an equation of pure degree `1` in a single variable group.
* `PaperLib.AlgebraicGeometry.IsIsolatedZero.of_equiv`: invariance of isolated zeros under variable
  and equation reindexing.
* `PaperLib.AlgebraicGeometry.univariate_bezout_card_isolatedZeros_le`: unconditional complex
  Bézout bound in dimension `1` under standard Lean axioms.
* `PaperLib.AlgebraicGeometry.bilinear_repeated_exists_card_zeros_gt_bezout`,
  `PaperLib.AlgebraicGeometry.overdetermined_exists_card_isolatedZeros_gt_bezout`,
  `PaperLib.AlgebraicGeometry.real_sum_sq_exists_card_isolatedZeros_gt_bezout`: unconditional
  sharpness counterexamples when dropping isolation, squareness, or algebraic closure.

## References

* A. Morgan and A. Sommese, *"A homotopy for solving general polynomial systems that respects
  m-homogeneous structures"*, Applied Mathematics and Computation **24**(2) (1987), 101–113,
  `doi:10.1016/0096-3003(87)90062-2`.
* W. Fulton, *Intersection Theory*, 2nd ed., Ergebnisse der Mathematik und ihrer Grenzgebiete (3)
  **2**, Springer-Verlag, Berlin, 1998, Example 8.4.2 and Theorem 12.3, ISBN `978-3-540-62046-4`.
* A. J. Sommese and C. W. Wampler, *The Numerical Solution of Systems of Polynomials Arising in
  Engineering and Science*, World Scientific, Hackensack, NJ, 2005, Chapter 8,
  ISBN `978-981-256-184-8`.
-/

public section

namespace PaperLib

namespace AlgebraicGeometry

open MvPolynomial
open scoped Topology

/-! ### 1. Partial group degrees and multidegree bounds -/

section GroupDegree

variable {κ R : Type*} [CommSemiring R] {r : κ → ℕ}

/-- The partial degree of `p : MvPolynomial (Σ l : κ, Fin (r l)) R` in the `l`-th variable group
`Fin (r l)`, defined as the supremum of `∑ v : Fin (r l), s ⟨l, v⟩` over `s ∈ p.support`. -/
noncomputable def groupDegree (l : κ) (p : MvPolynomial (Σ l : κ, Fin (r l)) R) : ℕ :=
  p.support.sup fun s ↦ ∑ v : Fin (r l), s ⟨l, v⟩

/-- Every exponent multi-index `s` in the support of `p` has `l`-group degree at most
`groupDegree l p`. -/
theorem le_groupDegree_of_mem_support {p : MvPolynomial (Σ l : κ, Fin (r l)) R}
    {s : (Σ l : κ, Fin (r l)) →₀ ℕ} (hs : s ∈ p.support) (l : κ) :
    (∑ v : Fin (r l), s ⟨l, v⟩) ≤ groupDegree l p := by
  unfold groupDegree
  exact Finset.le_sup (f := fun s : (Σ l : κ, Fin (r l)) →₀ ℕ ↦ ∑ v : Fin (r l), s ⟨l, v⟩) hs

/-- Characterization of `groupDegree l p ≤ n` via the monomials in `p.support`. -/
theorem groupDegree_le_iff {p : MvPolynomial (Σ l : κ, Fin (r l)) R} {l : κ} {n : ℕ} :
    groupDegree l p ≤ n ↔ ∀ s ∈ p.support, (∑ v : Fin (r l), s ⟨l, v⟩) ≤ n := by
  unfold groupDegree
  exact Finset.sup_le_iff

@[simp]
theorem groupDegree_zero (l : κ) :
    groupDegree l (0 : MvPolynomial (Σ l : κ, Fin (r l)) R) = 0 := by
  simp [groupDegree]

@[simp]
theorem groupDegree_C (l : κ) (c : R) :
    groupDegree l (C c : MvPolynomial (Σ l : κ, Fin (r l)) R) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [groupDegree_le_iff]
  intro s hs
  rw [C_apply] at hs
  have hs0 : s = 0 := Finset.mem_singleton.mp (support_monomial_subset hs)
  subst hs0
  simp

@[simp]
theorem groupDegree_one (l : κ) :
    groupDegree l (1 : MvPolynomial (Σ l : κ, Fin (r l)) R) = 0 := by
  exact groupDegree_C l (1 : R)

/-- The `l`-group degree of a variable `X ⟨m, v⟩` is at most `1` when `m = l` and `0` otherwise. -/
theorem groupDegree_X_le [DecidableEq κ] (l m : κ) (v : Fin (r m)) :
    groupDegree l (X ⟨m, v⟩ : MvPolynomial (Σ l : κ, Fin (r l)) R) ≤
      if m = l then 1 else 0 := by
  rw [groupDegree_le_iff]
  intro s hs
  rw [X] at hs
  have hs1 : s = Finsupp.single ⟨m, v⟩ 1 :=
    Finset.mem_singleton.mp (support_monomial_subset hs)
  subst hs1
  by_cases hml : m = l
  · subst hml
    simp only [↓reduceIte]
    have hsum :
        (∑ w : Fin (r m), (Finsupp.single (⟨m, v⟩ : Σ l : κ, Fin (r l)) 1) ⟨m, w⟩) = 1 := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hwm
        have hne : (⟨m, w⟩ : Σ l : κ, Fin (r l)) ≠ ⟨m, v⟩ := fun h ↦
          hwm (eq_of_heq (Sigma.mk.inj h).2)
        exact Finsupp.single_eq_of_ne hne
      · intro hv
        exact (hv (Finset.mem_univ v)).elim
    rw [hsum]
  · simp only [hml, ↓reduceIte]
    apply Nat.le_of_eq
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hne : (⟨l, w⟩ : Σ l : κ, Fin (r l)) ≠ ⟨m, v⟩ := fun h ↦
      hml (Sigma.mk.inj h).1.symm
    exact Finsupp.single_eq_of_ne hne

@[simp]
theorem groupDegree_X [Nontrivial R] [DecidableEq κ] (l m : κ) (v : Fin (r m)) :
    groupDegree l (X ⟨m, v⟩ : MvPolynomial (Σ l : κ, Fin (r l)) R) =
      if m = l then 1 else 0 := by
  apply le_antisymm (groupDegree_X_le l m v)
  by_cases hml : m = l
  · subst hml
    simp only [↓reduceIte]
    have hmem :
        Finsupp.single (⟨m, v⟩ : Σ l : κ, Fin (r l)) 1 ∈
          (X ⟨m, v⟩ : MvPolynomial (Σ l : κ, Fin (r l)) R).support := by
      rw [X, mem_support_iff, coeff_monomial]
      simp
    have hle := le_groupDegree_of_mem_support hmem m
    have hsum :
        (∑ w : Fin (r m), (Finsupp.single (⟨m, v⟩ : Σ l : κ, Fin (r l)) 1) ⟨m, w⟩) = 1 := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hwm
        have hne : (⟨m, w⟩ : Σ l : κ, Fin (r l)) ≠ ⟨m, v⟩ := fun h ↦
          hwm (eq_of_heq (Sigma.mk.inj h).2)
        exact Finsupp.single_eq_of_ne hne
      · intro hv
        exact (hv (Finset.mem_univ v)).elim
    rwa [hsum] at hle
  · simp only [hml, ↓reduceIte]
    exact Nat.zero_le _

/-- Subadditivity of `groupDegree` under polynomial addition. -/
theorem groupDegree_add_le (l : κ) (p q : MvPolynomial (Σ l : κ, Fin (r l)) R) :
    groupDegree l (p + q) ≤ max (groupDegree l p) (groupDegree l q) := by
  classical
  rw [groupDegree_le_iff]
  intro s hs
  rcases Finset.mem_union.mp (support_add hs) with h | h
  · exact (le_groupDegree_of_mem_support h l).trans (le_max_left _ _)
  · exact (le_groupDegree_of_mem_support h l).trans (le_max_right _ _)

/-- Finite-sum bound for `groupDegree`. -/
theorem groupDegree_sum_le {α : Type*} (t : Finset α)
    (f : α → MvPolynomial (Σ l : κ, Fin (r l)) R) (l : κ) {n : ℕ}
    (hf : ∀ a ∈ t, groupDegree l (f a) ≤ n) :
    groupDegree l (∑ a ∈ t, f a) ≤ n := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (groupDegree_add_le l _ _).trans
      (max_le (hf a (Finset.mem_insert_self a t))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

/-- Scalar multiplication by `C c` does not increase `groupDegree`. -/
theorem groupDegree_C_mul_le (l : κ) (c : R) (p : MvPolynomial (Σ l : κ, Fin (r l)) R) :
    groupDegree l (C c * p) ≤ groupDegree l p := by
  rw [groupDegree_le_iff]
  intro s hs
  rw [← smul_eq_C_mul] at hs
  exact le_groupDegree_of_mem_support (support_smul hs) l

/-- Subadditivity of `groupDegree` under polynomial multiplication. -/
theorem groupDegree_mul_le (l : κ) (p q : MvPolynomial (Σ l : κ, Fin (r l)) R) :
    groupDegree l (p * q) ≤ groupDegree l p + groupDegree l q := by
  classical
  rw [groupDegree_le_iff]
  intro s hs
  obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_add.mp (support_mul p q hs)
  simp only [Finsupp.add_apply, Finset.sum_add_distrib]
  exact Nat.add_le_add (le_groupDegree_of_mem_support hs₁ l)
    (le_groupDegree_of_mem_support hs₂ l)

/-- A polynomial `p` is multidegree-bounded by `d : κ → ℕ` if for every group `l : κ`, the partial
degree `groupDegree l p` is at most `d l`. -/
def IsMultidegreeBounded (d : κ → ℕ) (p : MvPolynomial (Σ l : κ, Fin (r l)) R) : Prop :=
  ∀ l : κ, groupDegree l p ≤ d l

/-- Characterization of `IsMultidegreeBounded d p` via partial group degrees. -/
theorem isMultidegreeBounded_iff {d : κ → ℕ} {p : MvPolynomial (Σ l : κ, Fin (r l)) R} :
    IsMultidegreeBounded d p ↔ ∀ l : κ, groupDegree l p ≤ d l := by
  unfold IsMultidegreeBounded
  rfl

/-- Every polynomial is multidegree-bounded by its own `groupDegree` profile. -/
theorem isMultidegreeBounded_groupDegree (p : MvPolynomial (Σ l : κ, Fin (r l)) R) :
    IsMultidegreeBounded (fun l ↦ groupDegree l p) p := by
  unfold IsMultidegreeBounded
  exact fun _ ↦ le_rfl

/-- Monotonicity of `IsMultidegreeBounded` in the degree bound `d`. -/
theorem IsMultidegreeBounded.mono {d₁ d₂ : κ → ℕ}
    {p : MvPolynomial (Σ l : κ, Fin (r l)) R}
    (hp : IsMultidegreeBounded d₁ p) (hd : ∀ l : κ, d₁ l ≤ d₂ l) :
    IsMultidegreeBounded d₂ p := by
  unfold IsMultidegreeBounded at hp ⊢
  exact fun l ↦ (hp l).trans (hd l)

@[simp]
theorem isMultidegreeBounded_zero (d : κ → ℕ) :
    IsMultidegreeBounded d (0 : MvPolynomial (Σ l : κ, Fin (r l)) R) := by
  unfold IsMultidegreeBounded
  intro l
  simp

theorem isMultidegreeBounded_C (d : κ → ℕ) (c : R) :
    IsMultidegreeBounded d (C c : MvPolynomial (Σ l : κ, Fin (r l)) R) := by
  unfold IsMultidegreeBounded
  intro l
  simp

theorem isMultidegreeBounded_one (d : κ → ℕ) :
    IsMultidegreeBounded d (1 : MvPolynomial (Σ l : κ, Fin (r l)) R) := by
  exact isMultidegreeBounded_C d 1

theorem isMultidegreeBounded_X [DecidableEq κ] (m : κ) (v : Fin (r m)) :
    IsMultidegreeBounded (Pi.single m 1)
      (X ⟨m, v⟩ : MvPolynomial (Σ l : κ, Fin (r l)) R) := by
  unfold IsMultidegreeBounded
  intro l
  refine (groupDegree_X_le l m v).trans ?_
  by_cases hml : m = l
  · subst hml
    simp
  · simp [hml]

theorem IsMultidegreeBounded.add {d : κ → ℕ}
    {p q : MvPolynomial (Σ l : κ, Fin (r l)) R}
    (hp : IsMultidegreeBounded d p) (hq : IsMultidegreeBounded d q) :
    IsMultidegreeBounded d (p + q) := by
  unfold IsMultidegreeBounded at hp hq ⊢
  exact fun l ↦ (groupDegree_add_le l p q).trans (max_le (hp l) (hq l))

theorem IsMultidegreeBounded.sum {α : Type*} (t : Finset α)
    (f : α → MvPolynomial (Σ l : κ, Fin (r l)) R) {d : κ → ℕ}
    (hf : ∀ a ∈ t, IsMultidegreeBounded d (f a)) :
    IsMultidegreeBounded d (∑ a ∈ t, f a) := by
  unfold IsMultidegreeBounded at hf ⊢
  exact fun l ↦ groupDegree_sum_le t f l fun a ha ↦ hf a ha l

theorem IsMultidegreeBounded.C_mul {d : κ → ℕ}
    {p : MvPolynomial (Σ l : κ, Fin (r l)) R}
    (hp : IsMultidegreeBounded d p) (c : R) :
    IsMultidegreeBounded d (C c * p) := by
  unfold IsMultidegreeBounded at hp ⊢
  exact fun l ↦ (groupDegree_C_mul_le l c p).trans (hp l)

theorem IsMultidegreeBounded.mul {d₁ d₂ : κ → ℕ}
    {p q : MvPolynomial (Σ l : κ, Fin (r l)) R}
    (hp : IsMultidegreeBounded d₁ p) (hq : IsMultidegreeBounded d₂ q) :
    IsMultidegreeBounded (d₁ + d₂) (p * q) := by
  unfold IsMultidegreeBounded at hp hq ⊢
  exact fun l ↦ (groupDegree_mul_le l p q).trans (Nat.add_le_add (hp l) (hq l))

end GroupDegree

section GroupDegreeRing

variable {κ R : Type*} [CommRing R] {r : κ → ℕ}

@[simp]
theorem groupDegree_neg (l : κ) (p : MvPolynomial (Σ l : κ, Fin (r l)) R) :
    groupDegree l (-p) = groupDegree l p := by
  have hsupp : (-p).support = p.support := by
    ext s
    simp
  simp [groupDegree, hsupp]

theorem groupDegree_sub_le (l : κ) (p q : MvPolynomial (Σ l : κ, Fin (r l)) R) :
    groupDegree l (p - q) ≤ max (groupDegree l p) (groupDegree l q) := by
  rw [sub_eq_add_neg]
  exact (groupDegree_add_le l p (-q)).trans (by rw [groupDegree_neg])

theorem IsMultidegreeBounded.neg {d : κ → ℕ}
    {p : MvPolynomial (Σ l : κ, Fin (r l)) R} (hp : IsMultidegreeBounded d p) :
    IsMultidegreeBounded d (-p) := by
  unfold IsMultidegreeBounded at hp ⊢
  intro l
  simpa using hp l

theorem IsMultidegreeBounded.sub {d : κ → ℕ}
    {p q : MvPolynomial (Σ l : κ, Fin (r l)) R}
    (hp : IsMultidegreeBounded d p) (hq : IsMultidegreeBounded d q) :
    IsMultidegreeBounded d (p - q) := by
  unfold IsMultidegreeBounded at hp hq ⊢
  exact fun l ↦ (groupDegree_sub_le l p q).trans (max_le (hp l) (hq l))

end GroupDegreeRing

/-! ### 2. Isolated zeros of polynomial systems -/

section IsolatedZeros

/-- A point `z : σ → K` is an isolated zero of a polynomial system `F : ι → MvPolynomial σ K` over
a topological commutative semiring `K` if all `F j` vanish at `z` and some neighborhood `U ∈ 𝓝 z`
in the product topology contains no other common zero of `F`. -/
def IsIsolatedZero {σ ι K : Type*} [CommSemiring K] [TopologicalSpace K]
    (F : ι → MvPolynomial σ K) (z : σ → K) : Prop :=
  (∀ j : ι, MvPolynomial.eval z (F j) = 0) ∧
    ∃ U ∈ 𝓝 z, ∀ w ∈ U, (∀ j : ι, MvPolynomial.eval w (F j) = 0) → w = z

/-- Characterization of `IsIsolatedZero F z`. -/
theorem isIsolatedZero_iff {σ ι K : Type*} [CommSemiring K] [TopologicalSpace K]
    {F : ι → MvPolynomial σ K} {z : σ → K} :
    IsIsolatedZero F z ↔
      (∀ j : ι, MvPolynomial.eval z (F j) = 0) ∧
        ∃ U ∈ 𝓝 z, ∀ w ∈ U, (∀ j : ι, MvPolynomial.eval w (F j) = 0) → w = z := by
  unfold IsIsolatedZero
  rfl

/-- Every isolated zero of `F` evaluates each polynomial `F j` to `0`. -/
theorem IsIsolatedZero.eval_eq_zero {σ ι K : Type*} [CommSemiring K] [TopologicalSpace K]
    {F : ι → MvPolynomial σ K} {z : σ → K} (hz : IsIsolatedZero F z) (j : ι) :
    MvPolynomial.eval z (F j) = 0 := by
  exact hz.1 j

/-- Reindexing variables along `eσ : σ₁ ≃ σ₂` and equations along `eι : ι₁ ≃ ι₂` preserves
isolated zeros. -/
theorem IsIsolatedZero.of_equiv {σ₁ σ₂ ι₁ ι₂ K : Type*} [CommSemiring K] [TopologicalSpace K]
    {F : ι₁ → MvPolynomial σ₁ K} {z : σ₁ → K} (hz : IsIsolatedZero F z)
    (eσ : σ₁ ≃ σ₂) (eι : ι₁ ≃ ι₂) :
    IsIsolatedZero (fun j₂ : ι₂ ↦ MvPolynomial.rename eσ (F (eι.symm j₂)))
      (z ∘ eσ.symm) := by
  rcases hz with ⟨hzero, U, hU, hiso⟩
  refine ⟨fun j₂ ↦ ?_, ?_⟩
  · rw [MvPolynomial.eval_rename]
    have hcomp : (z ∘ eσ.symm) ∘ eσ = z := by
      ext i
      simp
    rw [hcomp]
    exact hzero (eι.symm j₂)
  · let g : (σ₂ → K) → (σ₁ → K) := fun w ↦ w ∘ eσ
    have hg_cont : Continuous g := continuous_pi fun i₁ ↦ continuous_apply (eσ i₁)
    have hg_z : g (z ∘ eσ.symm) = z := by
      ext i₁
      simp [g]
    refine ⟨g ⁻¹' U, ?_, fun w hw hzw ↦ ?_⟩
    · rw [← hg_z] at hU
      exact hg_cont.continuousAt hU
    · have hw_zero : ∀ j₁ : ι₁, MvPolynomial.eval (w ∘ eσ) (F j₁) = 0 := fun j₁ ↦ by
        have hj := hzw (eι j₁)
        dsimp only at hj
        rw [eι.symm_apply_apply, MvPolynomial.eval_rename] at hj
        exact hj
      have heq := hiso (w ∘ eσ) hw hw_zero
      ext i₂
      simpa using congrFun heq (eσ.symm i₂)

end IsolatedZeros

/-! ### 3. Multihomogeneous Chow polynomial and Bézout bound -/

section ChowBezout

/-- The formal multihomogeneous Chow polynomial
`∏ j : ι, ∑ l : κ, C (d j l) * X l ∈ MvPolynomial κ ℕ` associated to multidegree matrix
`d : ι → κ → ℕ`. -/
noncomputable def multihomogChowPoly {κ ι : Type*} [Fintype κ] [Fintype ι]
    (d : ι → κ → ℕ) : MvPolynomial κ ℕ :=
  ∏ j : ι, ∑ l : κ, MvPolynomial.C (d j l) * MvPolynomial.X l

/-- Formula for `multihomogChowPoly d` as a product of linear forms. -/
theorem multihomogChowPoly_eq_prod {κ ι : Type*} [Fintype κ] [Fintype ι]
    (d : ι → κ → ℕ) :
    multihomogChowPoly d = ∏ j : ι, ∑ l : κ, MvPolynomial.C (d j l) * MvPolynomial.X l := by
  unfold multihomogChowPoly
  rfl

/-- The target multi-exponent `l ↦ r l` in `κ →₀ ℕ` for variable groups of sizes `r : κ → ℕ`. -/
noncomputable def multihomogTargetExp {κ : Type*} [Fintype κ] (r : κ → ℕ) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm r

@[simp]
theorem multihomogTargetExp_apply {κ : Type*} [Fintype κ] (r : κ → ℕ) (l : κ) :
    multihomogTargetExp r l = r l := by
  simp [multihomogTargetExp]

/-- The multihomogeneous Bézout bound `[∏ l, Y_l^{r_l}] ∏ j, (∑ l, d_{j,l} Y_l)` for a system of
equations with multidegree matrix `d : ι → κ → ℕ` in variable groups of sizes `r : κ → ℕ`. -/
noncomputable def multihomogBezoutBound {κ ι : Type*} [Fintype κ] [Fintype ι]
    (r : κ → ℕ) (d : ι → κ → ℕ) : ℕ :=
  (multihomogChowPoly d).coeff (multihomogTargetExp r)

/-- Characterization of `multihomogBezoutBound r d` as the `multihomogTargetExp r` coefficient of
`multihomogChowPoly d`. -/
theorem multihomogBezoutBound_eq_coeff_chowPoly {κ ι : Type*} [Fintype κ] [Fintype ι]
    (r : κ → ℕ) (d : ι → κ → ℕ) :
    multihomogBezoutBound r d = (multihomogChowPoly d).coeff (multihomogTargetExp r) := by
  unfold multihomogBezoutBound
  rfl

/-- Multiplicativity of `multihomogChowPoly` across a disjoint union `ι₁ ⊕ ι₂` of equations. -/
theorem multihomogChowPoly_sum {κ ι₁ ι₂ : Type*} [Fintype κ] [Fintype ι₁] [Fintype ι₂]
    (d : ι₁ ⊕ ι₂ → κ → ℕ) :
    multihomogChowPoly d =
      multihomogChowPoly (fun j₁ ↦ d (Sum.inl j₁)) *
        multihomogChowPoly (fun j₂ ↦ d (Sum.inr j₂)) := by
  unfold multihomogChowPoly
  exact Fintype.prod_sum_type _

/-- Evaluation of `multihomogChowPoly` for a block of `m` equations sharing a common multidegree
profile `w : κ → ℕ`. -/
theorem multihomogChowPoly_fin {κ : Type*} [Fintype κ] (m : ℕ) (w : κ → ℕ) :
    multihomogChowPoly (fun (_ : Fin m) ↦ w) =
      (∑ l : κ, MvPolynomial.C (w l) * MvPolynomial.X l) ^ m := by
  unfold multihomogChowPoly
  simp

private lemma coeff_mul_le_of_coeff_le {κ : Type*} {P₁ P₂ Q₁ Q₂ : MvPolynomial κ ℕ}
    (hP : ∀ m, P₁.coeff m ≤ P₂.coeff m) (hQ : ∀ m, Q₁.coeff m ≤ Q₂.coeff m)
    (m : κ →₀ ℕ) :
    (P₁ * Q₁).coeff m ≤ (P₂ * Q₂).coeff m := by
  classical
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_le_sum fun x _ ↦ Nat.mul_le_mul (hP x.1) (hQ x.2)

private lemma coeff_prod_le_of_coeff_le {κ α : Type*} (s : Finset α)
    (f g : α → MvPolynomial κ ℕ)
    (hfg : ∀ a ∈ s, ∀ m, (f a).coeff m ≤ (g a).coeff m) (m : κ →₀ ℕ) :
    (∏ a ∈ s, f a).coeff m ≤ (∏ a ∈ s, g a).coeff m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact coeff_mul_le_of_coeff_le (hfg a (Finset.mem_insert_self a s))
      (fun m' ↦ ih (fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb)) m') m

/-- Monotonicity of `multihomogBezoutBound` in the multidegree bounds `d₁ ≤ d₂`. -/
@[gcongr]
theorem multihomogBezoutBound_mono {κ ι : Type*} [Fintype κ] [Fintype ι]
    (r : κ → ℕ) {d₁ d₂ : ι → κ → ℕ} (hd : ∀ j l, d₁ j l ≤ d₂ j l) :
    multihomogBezoutBound r d₁ ≤ multihomogBezoutBound r d₂ := by
  classical
  unfold multihomogBezoutBound multihomogChowPoly
  refine coeff_prod_le_of_coeff_le Finset.univ _ _ (fun j _ m ↦ ?_) _
  rw [coeff_sum, coeff_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial, coeff_monomial, coeff_monomial]
  split_ifs
  · exact hd j l
  · exact le_rfl

/-- Multiplying a polynomial `P : MvPolynomial κ R` by `X l₀` shifts coefficients along
`Finsupp.single l₀ 1`. -/
theorem coeff_X_mul_add_single {κ R : Type*} [CommSemiring R] (l₀ : κ)
    (P : MvPolynomial κ R) (m : κ →₀ ℕ) :
    (X l₀ * P).coeff (m + Finsupp.single l₀ 1) = P.coeff m := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [X, monomial_mul_monomial, one_mul, add_comm (Finsupp.single l₀ 1) s, coeff_monomial,
      coeff_monomial]
    simp [add_left_inj]
  | add p q hp hq =>
    have hadd (a b : MvPolynomial κ R) : (a + b).coeff (m + Finsupp.single l₀ 1) =
        a.coeff (m + Finsupp.single l₀ 1) + b.coeff (m + Finsupp.single l₀ 1) :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_add a b) _
    have hadd' : (p + q).coeff m = p.coeff m + q.coeff m :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) m
    rw [mul_add, hadd, hadd', hp, hq]

/-- Peeling off a single equation of multidegree `Pi.single l₀ 1` (pure degree `1` in group `l₀`
and `0` in all other groups) when `1 ≤ r l₀` reduces `r l₀` by `1` in `multihomogBezoutBound`. -/
theorem multihomogBezoutBound_option_single {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] (r : κ → ℕ) (l₀ : κ) (hl₀ : 1 ≤ r l₀) (d : ι → κ → ℕ) :
    multihomogBezoutBound r (Option.elim · (Pi.single l₀ 1) d) =
      multihomogBezoutBound (Function.update r l₀ (r l₀ - 1)) d := by
  unfold multihomogBezoutBound multihomogChowPoly
  rw [Fintype.prod_option]
  simp only [Option.elim_none, Option.elim_some]
  have hlin :
      (∑ l : κ, MvPolynomial.C ((Pi.single l₀ 1 : κ → ℕ) l) * MvPolynomial.X l :
        MvPolynomial κ ℕ) = MvPolynomial.X l₀ := by
    rw [Finset.sum_eq_single l₀]
    · simp
    · intro l _ hll₀
      simp [Pi.single_eq_of_ne hll₀]
    · intro h
      exact (h (Finset.mem_univ l₀)).elim
  have hexp :
      multihomogTargetExp r =
        multihomogTargetExp (Function.update r l₀ (r l₀ - 1)) + Finsupp.single l₀ 1 := by
    refine Finsupp.ext fun l ↦ ?_
    by_cases h : l = l₀
    · subst h
      simp only [multihomogTargetExp_apply, Finsupp.add_apply, Function.update_self,
        Finsupp.single_eq_same]
      omega
    · simp [multihomogTargetExp_apply, Function.update_of_ne h, Finsupp.single_eq_of_ne h]
  rw [hlin, hexp, coeff_X_mul_add_single]

/-- Equation reindexing invariance of `multihomogBezoutBound`. -/
theorem multihomogBezoutBound_reindex_eqn {κ ι₁ ι₂ : Type*} [Fintype κ] [Fintype ι₁]
    [Fintype ι₂] (r : κ → ℕ) (d : ι₂ → κ → ℕ) (e : ι₁ ≃ ι₂) :
    multihomogBezoutBound r (fun j₁ ↦ d (e j₁)) = multihomogBezoutBound r d := by
  unfold multihomogBezoutBound multihomogChowPoly
  rw [Equiv.prod_comp e fun j₂ ↦ ∑ l : κ, MvPolynomial.C (d j₂ l) * MvPolynomial.X l]

end ChowBezout

/-! ### 4. Unconditional base case and hypothesis-sharpness counterexamples -/

section BaseAndSharpness

private abbrev uniVar0 : Σ l : Fin 1, Fin (![1] l) := ⟨0, ⟨0, by decide⟩⟩

private lemma uniVar0_uniq (w : Σ l : Fin 1, Fin (![1] l)) : w = uniVar0 := by
  rcases w with ⟨l, ⟨v, hv⟩⟩
  fin_cases l
  have hv0 : v = 0 := by
    change v < 1 at hv
    omega
  subst hv0
  rfl

private lemma coeff_aeval_X_fin_one (p : MvPolynomial (Σ l : Fin 1, Fin (![1] l)) ℂ) (k : ℕ) :
    (MvPolynomial.aeval (fun _ ↦ (Polynomial.X : Polynomial ℂ)) p).coeff k =
      p.coeff (Finsupp.single uniVar0 k) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    have hs_eq : s = Finsupp.single uniVar0 (s uniVar0) := by
      refine Finsupp.ext fun w ↦ ?_
      rw [uniVar0_uniq w]
      simp
    have hmon :
        MvPolynomial.aeval (fun _ ↦ (Polynomial.X : Polynomial ℂ)) (monomial s c) =
          Polynomial.monomial (s uniVar0) c := by
      rw [aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod]
      by_cases hs0 : s uniVar0 = 0
      · have hzero : s = 0 := by rw [hs_eq, hs0, Finsupp.single_zero]
        subst hzero
        simp
      · have hsupp : s.support = {uniVar0} := by
          ext w
          rw [uniVar0_uniq w]
          simp [hs0]
        rw [hsupp, Finset.prod_singleton, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, Polynomial.coeff_monomial, coeff_monomial]
    split_ifs with h1
    · have hk : s uniVar0 = k := by simpa using DFunLike.congr_fun h1 uniVar0
      rw [hk, Finsupp.single_eq_same]
    · have hk : k ≠ s uniVar0 := fun heq ↦ h1 (by rw [hs_eq, heq])
      rw [Finsupp.single_eq_of_ne hk]
  | add p q hp hq =>
    have hadd : (p + q).coeff (Finsupp.single uniVar0 k) =
        p.coeff (Finsupp.single uniVar0 k) + q.coeff (Finsupp.single uniVar0 k) :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) _
    rw [map_add, Polynomial.coeff_add, hadd, hp, hq]

/-- **Unconditional univariate complex Bézout bound**: for a `1 × 1` polynomial system
`F : Fin 1 → MvPolynomial (Σ l : Fin 1, Fin (![1] l)) ℂ`, any finite set `S` of isolated complex
zeros has cardinality at most `multihomogBezoutBound ![1] (fun j l ↦ groupDegree l (F j))`. -/
theorem univariate_bezout_card_isolatedZeros_le
    (F : Fin 1 → MvPolynomial (Σ l : Fin 1, Fin (![1] l)) ℂ)
    (S : Finset ((Σ l : Fin 1, Fin (![1] l)) → ℂ))
    (hS : ∀ z ∈ S, IsIsolatedZero F z) :
    S.card ≤ multihomogBezoutBound ![1] (fun j l ↦ groupDegree l (F j)) := by
  classical
  let p := F 0
  let q : Polynomial ℂ := MvPolynomial.aeval (fun _ ↦ (Polynomial.X : Polynomial ℂ)) p
  have hbez : multihomogBezoutBound ![1] (fun j l ↦ groupDegree l (F j)) = groupDegree 0 p := by
    unfold multihomogBezoutBound multihomogChowPoly
    rw [Fin.prod_univ_one, Fin.sum_univ_one, C_mul_X_eq_monomial, coeff_monomial]
    have hsingle : (Finsupp.single (0 : Fin 1) 1 : Fin 1 →₀ ℕ) = multihomogTargetExp ![1] := by
      refine Finsupp.ext fun l ↦ ?_
      fin_cases l
      simp [multihomogTargetExp]
    simp [hsingle, p]
  rw [hbez]
  by_cases hp0 : p = 0
  · have hS_empty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨_, U, hU, hiso⟩ := isIsolatedZero_iff.mp (hS z hz)
      rw [Metric.mem_nhds_iff] at hU
      obtain ⟨ε, hε, hball⟩ := hU
      let δ : ℂ := ((ε / 2 : ℝ) : ℂ)
      have hδ_ne : δ ≠ 0 := by
        dsimp [δ]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      let w : (Σ l : Fin 1, Fin (![1] l)) → ℂ := fun _ ↦ z uniVar0 + δ
      have hw_ball : w ∈ Metric.ball z ε := by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro u
        rw [uniVar0_uniq u]
        dsimp [w, δ]
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
      have hw_zero : ∀ j : Fin 1, MvPolynomial.eval w (F j) = 0 := fun j ↦ by
        fin_cases j
        simp [p, hp0]
      have hwz := congrFun (hiso w (hball hw_ball) hw_zero) uniVar0
      dsimp [w] at hwz
      exact hδ_ne (add_left_cancel (hwz.trans (add_zero (z uniVar0)).symm))
    rw [hS_empty, Finset.card_empty]
    exact Nat.zero_le _
  · have hq_ne : q ≠ 0 := by
      intro hq0
      apply hp0
      ext s
      have hs_eq : s = Finsupp.single uniVar0 (s uniVar0) := by
        refine Finsupp.ext fun u ↦ ?_
        rw [uniVar0_uniq u]
        simp
      rw [hs_eq, ← coeff_aeval_X_fin_one p (s uniVar0)]
      simp [q, hq0]
    have hdeg_le : q.natDegree ≤ groupDegree 0 p := by
      have hcoeff_ne : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
      rw [coeff_aeval_X_fin_one] at hcoeff_ne
      have hmem : Finsupp.single uniVar0 q.natDegree ∈ p.support := mem_support_iff.mpr hcoeff_ne
      have hle := le_groupDegree_of_mem_support hmem 0
      have hsum1 :
          (∑ v : Fin (![1] 0), (Finsupp.single uniVar0 q.natDegree) ⟨0, v⟩) = q.natDegree := by
        rw [Finset.sum_eq_single ⟨0, by decide⟩]
        · change (Finsupp.single uniVar0 q.natDegree) uniVar0 = q.natDegree
          simp
        · rintro ⟨v, hv⟩ _ hne
          exfalso
          apply hne
          ext
          change v < 1 at hv
          dsimp
          omega
        · intro h
          exact (h (Finset.mem_univ _)).elim
      rwa [hsum1] at hle
    have hinj : Set.InjOn (fun z : (Σ l : Fin 1, Fin (![1] l)) → ℂ ↦ z uniVar0) S := by
      intro z₁ _ z₂ _ h12
      ext u
      rw [uniVar0_uniq u]
      exact h12
    have hsub : S.image (fun z ↦ z uniVar0) ⊆ q.roots.toFinset := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨z, hzS, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot]
      have heval :
          Polynomial.eval (z uniVar0) q = MvPolynomial.eval z p := by
        dsimp [q]
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
        | mul_X p₁ u hp₁ =>
          rw [uniVar0_uniq u]
          simp [hp₁]
      rw [heval]
      exact (hS z hzS).eval_eq_zero 0
    calc
      S.card = (S.image fun z ↦ z uniVar0).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ q.roots.card := Multiset.toFinset_card_le q.roots
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ ≤ groupDegree 0 p := hdeg_le

/-- **Sharpness of solution isolation**: on `ℂ × ℂ` (`κ = Fin 2`, `r = ![1, 1]`), the repeated
bilinear system `F_0 = F_1 = X ⟨0, 0⟩ * X ⟨1, 0⟩` has multihomogeneous Bézout bound `2`, yet admits
finite sets of common zeros of cardinality `3 > 2` along the positive-dimensional zero component
`{0} × ℂ`. -/
theorem bilinear_repeated_exists_card_zeros_gt_bezout :
    let F : Fin 2 → MvPolynomial (Σ l : Fin 2, Fin (![1, 1] l)) ℂ :=
      fun _ ↦ X ⟨0, ⟨0, by decide⟩⟩ * X ⟨1, ⟨0, by decide⟩⟩
    multihomogBezoutBound ![1, 1] (fun j l ↦ groupDegree l (F j)) = 2 ∧
      ∃ S : Finset ((Σ l : Fin 2, Fin (![1, 1] l)) → ℂ),
        (∀ z ∈ S, ∀ j : Fin 2, MvPolynomial.eval z (F j) = 0) ∧
          multihomogBezoutBound ![1, 1] (fun j l ↦ groupDegree l (F j)) < S.card := by
  classical
  intro F
  let v₀ : Σ l : Fin 2, Fin (![1, 1] l) := ⟨0, ⟨0, by decide⟩⟩
  let v₁ : Σ l : Fin 2, Fin (![1, 1] l) := ⟨1, ⟨0, by decide⟩⟩
  let m01 : (Σ l : Fin 2, Fin (![1, 1] l)) →₀ ℕ := Finsupp.single v₀ 1 + Finsupp.single v₁ 1
  have hm01_supp :
      m01 ∈ (X v₀ * X v₁ : MvPolynomial (Σ l : Fin 2, Fin (![1, 1] l)) ℂ).support := by
    dsimp [m01]
    rw [X, X, monomial_mul_monomial, one_mul, mem_support_iff, coeff_monomial]
    simp
  have hdeg0 : ∀ j : Fin 2, groupDegree 0 (F j) = 1 := fun _ ↦ by
    change groupDegree 0 (X v₀ * X v₁) = 1
    apply le_antisymm
    · refine (groupDegree_mul_le 0 _ _).trans ?_
      have h0 : groupDegree 0 (X v₀ : MvPolynomial (Σ l : Fin 2, Fin (![1, 1] l)) ℂ) = 1 :=
        (groupDegree_X 0 0 ⟨0, by decide⟩).trans rfl
      have h1 : groupDegree 0 (X v₁ : MvPolynomial (Σ l : Fin 2, Fin (![1, 1] l)) ℂ) = 0 :=
        (groupDegree_X 0 1 ⟨0, by decide⟩).trans rfl
      omega
    · have hle := le_groupDegree_of_mem_support hm01_supp 0
      have hsum : (∑ v : Fin (![1, 1] 0), m01 ⟨0, v⟩) = 1 := by
        rw [Finset.sum_eq_single ⟨0, by decide⟩]
        · change m01 v₀ = 1
          have hne : v₀ ≠ v₁ := by decide
          simp [m01, Finsupp.single_eq_of_ne hne]
        · rintro ⟨v, hv⟩ _ hne
          exfalso
          apply hne
          ext
          change v < 1 at hv
          dsimp
          omega
        · intro h
          exact (h (Finset.mem_univ _)).elim
      rwa [hsum] at hle
  have hdeg1 : ∀ j : Fin 2, groupDegree 1 (F j) = 1 := fun _ ↦ by
    change groupDegree 1 (X v₀ * X v₁) = 1
    apply le_antisymm
    · refine (groupDegree_mul_le 1 _ _).trans ?_
      have h0 : groupDegree 1 (X v₀ : MvPolynomial (Σ l : Fin 2, Fin (![1, 1] l)) ℂ) = 0 :=
        (groupDegree_X 1 0 ⟨0, by decide⟩).trans rfl
      have h1 : groupDegree 1 (X v₁ : MvPolynomial (Σ l : Fin 2, Fin (![1, 1] l)) ℂ) = 1 :=
        (groupDegree_X 1 1 ⟨0, by decide⟩).trans rfl
      omega
    · have hle := le_groupDegree_of_mem_support hm01_supp 1
      have hsum : (∑ v : Fin (![1, 1] 1), m01 ⟨1, v⟩) = 1 := by
        rw [Finset.sum_eq_single ⟨0, by decide⟩]
        · change m01 v₁ = 1
          have hne : v₁ ≠ v₀ := by decide
          simp [m01, Finsupp.single_eq_of_ne hne]
        · rintro ⟨v, hv⟩ _ hne
          exfalso
          apply hne
          ext
          change v < 1 at hv
          dsimp
          omega
        · intro h
          exact (h (Finset.mem_univ _)).elim
      rwa [hsum] at hle
  have hbez : multihomogBezoutBound ![1, 1] (fun j l ↦ groupDegree l (F j)) = 2 := by
    unfold multihomogBezoutBound multihomogChowPoly
    rw [Fin.prod_univ_two]
    simp only [Fin.sum_univ_two, hdeg0, hdeg1, map_one, one_mul]
    let t : Fin 2 →₀ ℕ := multihomogTargetExp ![1, 1]
    have hadd (a b : MvPolynomial (Fin 2) ℕ) : (a + b).coeff t = a.coeff t + b.coeff t :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_add a b) t
    rw [add_mul, mul_add, mul_add, X, X, monomial_mul_monomial, monomial_mul_monomial,
      monomial_mul_monomial, monomial_mul_monomial, one_mul]
    change (((monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 0 1)) 1 +
          (monomial (Finsupp.single 0 1 + Finsupp.single 1 1)) 1) +
        ((monomial (Finsupp.single 1 1 + Finsupp.single 0 1)) 1 +
          (monomial (Finsupp.single 1 1 + Finsupp.single 1 1)) 1)).coeff t = 2
    rw [hadd, hadd, hadd]
    simp only [coeff_monomial]
    have h00 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 0 1 ≠ t := by
      intro h
      have := DFunLike.congr_fun h 1
      simp [t] at this
    have h01 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 = t := by
      refine Finsupp.ext fun i ↦ ?_
      fin_cases i <;> simp [t]
    have h10 : Finsupp.single (1 : Fin 2) 1 + Finsupp.single 0 1 = t := by
      refine Finsupp.ext fun i ↦ ?_
      fin_cases i <;> simp [t]
    have h11 : Finsupp.single (1 : Fin 2) 1 + Finsupp.single 1 1 ≠ t := by
      intro h
      have := DFunLike.congr_fun h 0
      simp [t] at this
    simp [h00, h01, h10, h11]
  refine ⟨hbez, ?_⟩
  let pt : Fin 3 → ((Σ l : Fin 2, Fin (![1, 1] l)) → ℂ) :=
    fun k u ↦ if u.1 = 0 then 0 else (k.1 : ℂ)
  have hpt_inj : Function.Injective pt := by
    intro k₁ k₂ hk
    have h1 := congrFun hk v₁
    simp only [pt, v₁, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Nat.cast_inj] at h1
    exact Fin.ext h1
  refine ⟨Finset.univ.image pt, ?_, ?_⟩
  · intro z hz j
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    simp [F, pt]
  · rw [hbez, Finset.card_image_of_injective _ hpt_inj, Finset.card_fin]
    omega

/-- **Sharpness of the square-system hypothesis (`card ι = ∑ l, r l`)**: on `ℂ^1` (`κ = Fin 1`,
`r = ![1]`) with `2` equations `F_0 = F_1 = X ⟨0, 0⟩`, the origin is an isolated complex zero
(`S.card = 1`), whereas `multihomogBezoutBound ![1] (fun j l ↦ groupDegree l (F j)) = 0`. -/
theorem overdetermined_exists_card_isolatedZeros_gt_bezout :
    let F : Fin 2 → MvPolynomial (Σ l : Fin 1, Fin (![1] l)) ℂ :=
      fun _ ↦ X ⟨0, ⟨0, by decide⟩⟩
    multihomogBezoutBound ![1] (fun j l ↦ groupDegree l (F j)) = 0 ∧
      ∃ S : Finset ((Σ l : Fin 1, Fin (![1] l)) → ℂ),
        (∀ z ∈ S, IsIsolatedZero F z) ∧
          multihomogBezoutBound ![1] (fun j l ↦ groupDegree l (F j)) < S.card := by
  classical
  intro F
  have hdeg : ∀ j : Fin 2, groupDegree 0 (F j) = 1 := fun _ ↦
    (groupDegree_X 0 0 ⟨0, by decide⟩).trans rfl
  have hbez : multihomogBezoutBound ![1] (fun j l ↦ groupDegree l (F j)) = 0 := by
    unfold multihomogBezoutBound multihomogChowPoly
    rw [Fin.prod_univ_two]
    simp only [Fin.sum_univ_one, hdeg, map_one, one_mul]
    rw [X, monomial_mul_monomial, one_mul, coeff_monomial]
    have hne : Finsupp.single (0 : Fin 1) 1 + Finsupp.single 0 1 ≠ multihomogTargetExp ![1] := by
      intro h
      have h0 := DFunLike.congr_fun h 0
      simp [multihomogTargetExp] at h0
    simp [hne]
  refine ⟨hbez, {(0 : (Σ l : Fin 1, Fin (![1] l)) → ℂ)}, ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    refine isIsolatedZero_iff.mpr ⟨fun _ ↦ by simp [F], Set.univ, Filter.univ_mem, fun w _ hw ↦ ?_⟩
    ext u
    rw [uniVar0_uniq u]
    simpa [F, uniVar0] using hw 0
  · rw [hbez]
    simp

/-- **Sharpness of algebraic closure (`ℂ` vs `ℝ`)**: over `ℝ` on `ℝ^2` (`κ = Fin 1`, `r = ![2]`),
the square `2`-equation system `F_0 = X ⟨0, 0⟩ ^ 2 + X ⟨0, 1⟩ ^ 2`, `F_1 = 0` has `(0, 0)` as an
isolated real zero (`S.card = 1`), whereas `multihomogBezoutBound = 0`. -/
theorem real_sum_sq_exists_card_isolatedZeros_gt_bezout :
    let F : Fin 2 → MvPolynomial (Σ l : Fin 1, Fin (![2] l)) ℝ :=
      ![X ⟨0, ⟨0, by decide⟩⟩ ^ 2 + X ⟨0, ⟨1, by decide⟩⟩ ^ 2, 0]
    Fintype.card (Fin 2) = (∑ l : Fin 1, (![2] : Fin 1 → ℕ) l) ∧
      multihomogBezoutBound ![2] (fun j l ↦ groupDegree l (F j)) = 0 ∧
      ∃ S : Finset ((Σ l : Fin 1, Fin (![2] l)) → ℝ),
        (∀ z ∈ S, IsIsolatedZero F z) ∧
          multihomogBezoutBound ![2] (fun j l ↦ groupDegree l (F j)) < S.card := by
  classical
  intro F
  let u₀ : Σ l : Fin 1, Fin (![2] l) := ⟨0, ⟨0, by decide⟩⟩
  let u₁ : Σ l : Fin 1, Fin (![2] l) := ⟨0, ⟨1, by decide⟩⟩
  have hbez : multihomogBezoutBound ![2] (fun j l ↦ groupDegree l (F j)) = 0 := by
    unfold multihomogBezoutBound multihomogChowPoly
    rw [Fin.prod_univ_two]
    have hF1 : F 1 = 0 := rfl
    simp [hF1]
  refine ⟨by simp, hbez, {(0 : (Σ l : Fin 1, Fin (![2] l)) → ℝ)}, ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    refine isIsolatedZero_iff.mpr
      ⟨fun j ↦ by fin_cases j <;> simp [F], Set.univ, Filter.univ_mem, fun w _ hw ↦ ?_⟩
    have hw0 : (w u₀) ^ 2 + (w u₁) ^ 2 = 0 := by
      simpa [F, u₀, u₁] using hw 0
    have h1 : w u₀ = 0 := by nlinarith [sq_nonneg (w u₀), sq_nonneg (w u₁)]
    have h2 : w u₁ = 0 := by nlinarith [sq_nonneg (w u₀), sq_nonneg (w u₁)]
    ext ⟨l, ⟨v, hv⟩⟩
    fin_cases l
    have hv_lt : v < 2 := hv
    have hv_cases : v = 0 ∨ v = 1 := by omega
    rcases hv_cases with rfl | rfl
    · exact h1
    · exact h2
  · rw [hbez]
    simp

end BaseAndSharpness

end AlgebraicGeometry

end PaperLib
