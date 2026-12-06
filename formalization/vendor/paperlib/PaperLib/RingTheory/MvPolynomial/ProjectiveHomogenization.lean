module

public import TauCeti.Analysis.MvPolynomial.Sphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Projective Homogenization, Sphere Closure, and Spherical Zero-Set Nullity

This module develops projective homogenization for multivariate polynomials of bounded total
degree, the projective sphere lift and closure on the Euclidean unit sphere, and measure-theoretic
nullity of homogeneous polynomial zero loci under the uniform sphere measure.

Building directly on `TauCeti.RingTheory.MvPolynomial.Dehomogenization`,
`TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree`, `TauCeti.Analysis.MvPolynomial.Sphere`,
`TauCeti.MeasureTheory.Constructions.HaarToSphere`,
`TauCeti.Probability.Distributions.Uniform.Sphere.Basic`, and
`TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus`, this module establishes:

1. **Projective homogenization linear equivalence**: over any commutative semiring `R`,
   `MvPolynomial.projHomogenize n m` pads the degree-`j` homogeneous component of
   `rename Fin.succ p` with `X 0 ^ (m - j)`, yielding the `R`-linear equivalence
   `MvPolynomial.projHomogenizeLinearEquiv R n m` between `restrictTotalDegree (Fin n) R m` and
   `homogeneousSubmodule (Fin (n + 1)) R m` with inverse `TauCeti.dehomogenize 0`, projective
   evaluation formulas (`eval_projHomogenize_cons_one`, `eval_projHomogenize_of_ne_zero`), and
   the real homogeneous squared-norm power `MvPolynomial.sumSqPowHomog n d`.
2. **Projective sphere lift and closure**: the affine lift `MvPolynomial.affineLift`, radial
   hemisphere map `MvPolynomial.toSphere`, and dehomogenization chart `MvPolynomial.fromSphere`
   yield `MvPolynomial.projSphereLift` and its compact antipodally symmetric closure
   `MvPolynomial.projSphereClosure`, an open-cone representation of `projSphereClosure (closure U)`
   (`MvPolynomial.exists_isOpen_closure_inter_sphere_eq_projSphereClosure`), and even-degree
   nonnegativity transfer (`MvPolynomial.forall_eval_nonneg_iff_projSphereClosure`).
3. **Spherical hypersurface zero-set nullity**: polar-coordinate disintegration of Lebesgue
   nullity shows that the unit-sphere zero locus of any nonzero homogeneous real polynomial has
   zero uniform sphere measure (`MvPolynomial.uniformSphereMeasure_setOf_eval_eq_zero`,
   `MvPolynomial.map_val_uniformSphereMeasure_setOf_eval_eq_zero`).
4. **Nontrivial witnesses**: explicit computations on `MvPolynomial (Fin 2) ℤ` and
   `EuclideanSpace ℝ (Fin 2)` witness projective homogenization, properness of projective sphere
   closures, nullity of homogeneous spherical zero loci, and sharpness of homogeneity.

## Main declarations

- `MvPolynomial.projHomogenize`, `MvPolynomial.isHomogeneous_projHomogenize`,
  `MvPolynomial.dehomogenize_zero_projHomogenize`, `MvPolynomial.projHomogenize_dehomogenize_zero`,
  `MvPolynomial.projHomogenizeLinearEquiv`, `MvPolynomial.eval_projHomogenize_cons_one`,
  `MvPolynomial.eval_projHomogenize_of_ne_zero`, `MvPolynomial.sumSqPowHomog`.
- `MvPolynomial.affineLift`, `MvPolynomial.toSphere`, `MvPolynomial.fromSphere`,
  `MvPolynomial.projSphereLift`, `MvPolynomial.projSphereClosure`,
  `MvPolynomial.projSphereLift_eq_union`, `MvPolynomial.isCompact_projSphereClosure`,
  `MvPolynomial.projSphereClosure_univ`, `MvPolynomial.neg_mem_projSphereClosure_iff`,
  `MvPolynomial.exists_isOpen_closure_inter_sphere_eq_projSphereClosure`,
  `MvPolynomial.forall_eval_nonneg_iff_projSphereClosure`.
- `MvPolynomial.volume_euclideanSpace_setOf_eval_eq_zero`,
  `MvPolynomial.toSphere_volume_setOf_eval_eq_zero`,
  `MvPolynomial.uniformSphereMeasure_setOf_eval_eq_zero`,
  `MvPolynomial.map_val_uniformSphereMeasure_setOf_eval_eq_zero`.
- `MvPolynomial.projHomogenize_X_zero_add_one_fin_two`,
  `MvPolynomial.exists_mem_projSphereClosure_halfspace`,
  `MvPolynomial.exists_mem_sphere_notMem_projSphereClosure_halfspace`,
  `MvPolynomial.uniformSphereMeasure_setOf_eval_X_zero_eq_zero`,
  `MvPolynomial.uniformSphereMeasure_setOf_eval_normSq_sub_one_eq_one`.
-/

public section

namespace MvPolynomial

/-! ### Projective homogenization linear equivalence -/

section ProjectiveHomogenization

variable {R : Type*} [CommSemiring R]

/-- The degree-`m` projective homogenization of a polynomial `p` in `n` variables, obtained by
shifting variables via `Fin.succ` and padding each degree-`j` homogeneous component (`j ≤ m`)
with `X 0 ^ (m - j)`. -/
noncomputable def projHomogenize (n m : ℕ) (p : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin (n + 1)) R :=
  ∑ j ∈ Finset.range (m + 1), homogeneousComponent j (rename Fin.succ p) * X 0 ^ (m - j)

theorem projHomogenize_def (n m : ℕ) (p : MvPolynomial (Fin n) R) :
    projHomogenize n m p =
      ∑ j ∈ Finset.range (m + 1), homogeneousComponent j (rename Fin.succ p) * X 0 ^ (m - j) := by
  rw [projHomogenize]

/-- Projective homogenization of degree `m` always produces a homogeneous polynomial of
degree `m`. -/
theorem isHomogeneous_projHomogenize (n m : ℕ) (p : MvPolynomial (Fin n) R) :
    (projHomogenize n m p).IsHomogeneous m := by
  rw [projHomogenize_def]
  refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
  have h := (homogeneousComponent_isHomogeneous j (rename Fin.succ p)).mul
    (isHomogeneous_X_pow (R := R) (0 : Fin (n + 1)) (m - j))
  rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] at h

/-- Projective homogenization lands in `homogeneousSubmodule (Fin (n + 1)) R m`. -/
theorem projHomogenize_mem_homogeneousSubmodule (n m : ℕ) (p : MvPolynomial (Fin n) R) :
    projHomogenize n m p ∈ homogeneousSubmodule (Fin (n + 1)) R m :=
  (mem_homogeneousSubmodule m _).mpr (isHomogeneous_projHomogenize n m p)

@[simp]
theorem projHomogenize_zero (n m : ℕ) : projHomogenize (R := R) n m 0 = 0 := by
  simp [projHomogenize_def]

@[simp]
theorem projHomogenize_add (n m : ℕ) (p q : MvPolynomial (Fin n) R) :
    projHomogenize n m (p + q) = projHomogenize n m p + projHomogenize n m q := by
  simp only [projHomogenize_def, map_add, add_mul, Finset.sum_add_distrib]

@[simp]
theorem projHomogenize_smul (n m : ℕ) (r : R) (p : MvPolynomial (Fin n) R) :
    projHomogenize n m (r • p) = r • projHomogenize n m p := by
  simp only [projHomogenize_def, map_smul, smul_mul_assoc, Finset.smul_sum]

@[simp]
theorem projHomogenize_C (n m : ℕ) (r : R) :
    projHomogenize n m (C r) = C r * X 0 ^ m := by
  rw [projHomogenize_def, rename_C, Finset.sum_eq_single 0]
  · simp [homogeneousComponent_zero]
  · intro j _ hj
    simp [homogeneousComponent_eq_zero j (C r) (by simp [Nat.pos_of_ne_zero hj])]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.succ_pos m))).elim

@[simp]
theorem projHomogenize_one (n m : ℕ) :
    projHomogenize (R := R) n m 1 = X 0 ^ m := by
  simpa only [map_one, one_mul] using projHomogenize_C (R := R) n m 1

/-- Homogenizing a variable `X i` to degree `m ≥ 1` gives `X i.succ * X 0 ^ (m - 1)`. -/
theorem projHomogenize_X {n m : ℕ} (hm : 1 ≤ m) (i : Fin n) :
    projHomogenize (R := R) n m (X i) = X i.succ * X 0 ^ (m - 1) := by
  rw [projHomogenize_def, rename_X, Finset.sum_eq_single 1]
  · rw [homogeneousComponent_eq_self (isHomogeneous_X R i.succ)]
  · intro j _ hj
    simp [homogeneousComponent_of_mem (isHomogeneous_X R i.succ), hj]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).elim

/-- Dehomogenizing at coordinate `0` inverts `projHomogenize n m` on polynomials of total degree
at most `m`. -/
theorem dehomogenize_zero_projHomogenize {n m : ℕ} {p : MvPolynomial (Fin n) R}
    (hp : p.totalDegree ≤ m) :
    TauCeti.dehomogenize 0 (projHomogenize n m p) = p := by
  have hp' : (rename Fin.succ p).totalDegree ≤ m := (totalDegree_rename_le _ _).trans hp
  rw [projHomogenize_def]
  simp only [map_sum, map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_pow,
    mul_one]
  rw [← map_sum, ← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hp')),
    sum_homogeneousComponent]
  · simpa only [Fin.succAbove_zero] using TauCeti.dehomogenize_rename_succAbove (R := R) 0 p
  · intro j _ hj
    exact homogeneousComponent_eq_zero _ _ (by simpa [Nat.lt_succ_iff] using hj)

/-- Homogenizing the `0`-th dehomogenization of a degree-`m` homogeneous polynomial recovers it. -/
theorem projHomogenize_dehomogenize_zero {n m : ℕ} {q : MvPolynomial (Fin (n + 1)) R}
    (hq : q.IsHomogeneous m) :
    projHomogenize n m (TauCeti.dehomogenize 0 q) = q :=
  TauCeti.dehomogenize_injOn (R := R) 0 m (isHomogeneous_projHomogenize n m _) hq
    (dehomogenize_zero_projHomogenize
      ((TauCeti.totalDegree_dehomogenize_le 0 q).trans hq.totalDegree_le))

variable (R) in
/-- Projective homogenization as an `R`-linear equivalence between polynomials in `n` variables
of total degree at most `m` and homogeneous polynomials of degree `m` in `n + 1` variables,
with inverse given by `TauCeti.dehomogenize 0`. -/
noncomputable def projHomogenizeLinearEquiv (n m : ℕ) :
    restrictTotalDegree (Fin n) R m ≃ₗ[R] homogeneousSubmodule (Fin (n + 1)) R m where
  toFun p := ⟨projHomogenize n m p.1, projHomogenize_mem_homogeneousSubmodule n m p.1⟩
  map_add' p q := Subtype.ext (projHomogenize_add n m p.1 q.1)
  map_smul' r p := Subtype.ext (projHomogenize_smul n m r p.1)
  invFun q :=
    ⟨TauCeti.dehomogenize 0 q.1,
      (mem_restrictTotalDegree (Fin n) m _).mpr
        ((TauCeti.totalDegree_dehomogenize_le 0 q.1).trans
          ((mem_homogeneousSubmodule m q.1).mp q.2).totalDegree_le)⟩
  left_inv p := Subtype.ext <|
    dehomogenize_zero_projHomogenize ((mem_restrictTotalDegree (Fin n) m p.1).mp p.2)
  right_inv q := Subtype.ext <|
    projHomogenize_dehomogenize_zero ((mem_homogeneousSubmodule m q.1).mp q.2)

@[simp]
theorem coe_projHomogenizeLinearEquiv_apply (n m : ℕ) (p : restrictTotalDegree (Fin n) R m) :
    ((projHomogenizeLinearEquiv R n m p : homogeneousSubmodule (Fin (n + 1)) R m) :
      MvPolynomial (Fin (n + 1)) R) = projHomogenize n m p.1 := by
  rfl

@[simp]
theorem coe_projHomogenizeLinearEquiv_symm_apply (n m : ℕ)
    (q : homogeneousSubmodule (Fin (n + 1)) R m) :
    (((projHomogenizeLinearEquiv R n m).symm q : restrictTotalDegree (Fin n) R m) :
      MvPolynomial (Fin n) R) = TauCeti.dehomogenize 0 q.1 := by
  rfl

/-- Evaluating a projective homogenization at `(1, x)` recovers `eval x p`. -/
theorem eval_projHomogenize_cons_one {n m : ℕ} {p : MvPolynomial (Fin n) R}
    (hp : p.totalDegree ≤ m) (x : Fin n → R) :
    eval (Fin.cons 1 x) (projHomogenize n m p) = eval x p := by
  rw [← Fin.insertNth_zero', ← TauCeti.eval_dehomogenize, dehomogenize_zero_projHomogenize hp]

/-- Evaluating a projective homogenization at `t • (1, x)` scales `eval x p` by `t ^ m`. -/
theorem eval_projHomogenize_smul_cons_one {n m : ℕ} {p : MvPolynomial (Fin n) R}
    (hp : p.totalDegree ≤ m) (t : R) (x : Fin n → R) :
    eval (t • Fin.cons 1 x) (projHomogenize n m p) = t ^ m * eval x p := by
  rw [(isHomogeneous_projHomogenize n m p).eval_smul, eval_projHomogenize_cons_one hp]

/-- Over a semifield, evaluating a projective homogenization at a vector `z` with `z 0 ≠ 0`
equals `(z 0) ^ m` times the evaluation of `p` at the affine coordinates `z i.succ / z 0`. -/
theorem eval_projHomogenize_of_ne_zero {K : Type*} [Semifield K] {n m : ℕ}
    {p : MvPolynomial (Fin n) K} (hp : p.totalDegree ≤ m) {z : Fin (n + 1) → K} (hz : z 0 ≠ 0) :
    eval z (projHomogenize n m p) = (z 0) ^ m * eval (fun i ↦ z i.succ / z 0) p := by
  have hdiv := TauCeti.eval_dehomogenize_div 0 (isHomogeneous_projHomogenize n m p) z hz
  rw [dehomogenize_zero_projHomogenize hp] at hdiv
  simp only [Fin.succAbove_zero] at hdiv
  rw [hdiv, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul]

/-- The homogeneous polynomial `(∑ i, X i ^ 2) ^ d` of degree `2 * d` in `n + 1` real variables. -/
noncomputable def sumSqPowHomog (n d : ℕ) : homogeneousSubmodule (Fin (n + 1)) ℝ (2 * d) :=
  ⟨normSq (Fin (n + 1)) ℝ ^ d,
    (mem_homogeneousSubmodule (2 * d) _).mpr ((isHomogeneous_normSq (Fin (n + 1)) ℝ).pow d)⟩

theorem sumSqPowHomog_def (n d : ℕ) :
    (sumSqPowHomog n d : MvPolynomial (Fin (n + 1)) ℝ) = normSq (Fin (n + 1)) ℝ ^ d := by
  rfl

@[simp]
theorem eval_sumSqPowHomog (n d : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    eval (fun i ↦ z i) (sumSqPowHomog n d : MvPolynomial (Fin (n + 1)) ℝ) = ‖z‖ ^ (2 * d) := by
  rw [sumSqPowHomog_def, map_pow, eval_normSq, ← EuclideanSpace.real_norm_sq_eq, ← pow_mul]

@[simp]
theorem sphereEval_sumSqPowHomog (n d : ℕ) :
    sphereEval (sumSqPowHomog n d : MvPolynomial (Fin (n + 1)) ℝ) = 1 := by
  rw [sumSqPowHomog_def, map_pow, sphereEval_normSq, one_pow]

/-- On the Euclidean unit sphere, `sumSqPowHomog n d` evaluates identically to `1`. -/
theorem eval_sumSqPowHomog_of_mem_sphere {n d : ℕ} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    eval (fun i ↦ z i) (sumSqPowHomog n d : MvPolynomial (Fin (n + 1)) ℝ) = 1 := by
  rw [eval_sumSqPowHomog, mem_sphere_zero_iff_norm.mp hz, one_pow]

end ProjectiveHomogenization

/-! ### Projective sphere lift and closure -/

section ProjectiveSphereClosure

open Filter Metric Set Topology

/-- The affine chart embedding `x ↦ (1, x)` from `ℝⁿ` into `ℝⁿ⁺¹`. -/
noncomputable def affineLift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons (1 : ℝ) (fun i ↦ x i))

theorem affineLift_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    affineLift x = WithLp.toLp 2 (Fin.cons (1 : ℝ) (fun i ↦ x i)) := by
  rw [affineLift]

@[simp]
theorem affineLift_apply_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    affineLift x 0 = 1 := by
  simp [affineLift_def]

@[simp]
theorem affineLift_apply_succ {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    affineLift x i.succ = x i := by
  simp [affineLift_def]

/-- The squared Euclidean norm of `(1, x)` is `1 + ‖x‖ ^ 2`. -/
theorem norm_affineLift_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖affineLift x‖ ^ 2 = 1 + ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp

/-- The affine lift `(1, x)` has Euclidean norm at least `1`. -/
theorem one_le_norm_affineLift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    1 ≤ ‖affineLift x‖ := by
  nlinarith [norm_affineLift_sq x, norm_nonneg (affineLift x), sq_nonneg ‖x‖]

/-- The affine lift `(1, x)` has strictly positive Euclidean norm. -/
theorem norm_affineLift_pos {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    0 < ‖affineLift x‖ :=
  lt_of_lt_of_le zero_lt_one (one_le_norm_affineLift x)

/-- The affine lift `(1, x)` is always nonzero. -/
theorem affineLift_ne_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    affineLift x ≠ 0 :=
  norm_pos_iff.mp (norm_affineLift_pos x)

/-- The affine lift `x ↦ (1, x)` is continuous. -/
theorem continuous_affineLift {n : ℕ} : Continuous (affineLift (n := n)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simpa using continuous_const
  · simpa using (EuclideanSpace.proj i).continuous

/-- The affine lift `x ↦ (1, x)` is injective. -/
theorem injective_affineLift {n : ℕ} : Function.Injective (affineLift (n := n)) := by
  intro x y h
  ext i
  simpa using congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z i.succ) h

/-- Radial projection of `x ∈ ℝⁿ` onto the upper hemisphere of `Sⁿ ⊆ ℝⁿ⁺¹`, sending `x` to
`‖(1, x)‖⁻¹ • (1, x)`. -/
noncomputable def toSphere {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  ‖affineLift x‖⁻¹ • affineLift x

theorem toSphere_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    toSphere x = ‖affineLift x‖⁻¹ • affineLift x := by
  rw [toSphere]

/-- Every image point `toSphere x` lies on the unit sphere `Sⁿ`. -/
theorem toSphere_mem_sphere {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    toSphere x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (affineLift_ne_zero x))

@[simp]
theorem norm_toSphere {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ‖toSphere x‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (toSphere_mem_sphere x)

theorem toSphere_apply_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    toSphere x 0 = ‖affineLift x‖⁻¹ := by
  simp [toSphere_def]

/-- The `0`-th coordinate of `toSphere x` is strictly positive. -/
theorem toSphere_apply_zero_pos {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 < toSphere x 0 := by
  rw [toSphere_apply_zero]
  exact inv_pos.mpr (norm_affineLift_pos x)

theorem toSphere_apply_succ {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    toSphere x i.succ = ‖affineLift x‖⁻¹ * x i := by
  simp [toSphere_def]

/-- The radial hemisphere map `toSphere` is continuous. -/
theorem continuous_toSphere {n : ℕ} : Continuous (toSphere (n := n)) :=
  (continuous_affineLift.norm.inv₀ fun x ↦ (norm_affineLift_pos x).ne').smul continuous_affineLift

/-- The affine chart map `z ↦ (z₁ / z₀, …, zₙ / z₀)` from `ℝⁿ⁺¹` to `ℝⁿ` (totalized at `z₀ = 0`
by `0`). -/
noncomputable def fromSphere {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ z i.succ / z 0)

theorem fromSphere_def {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) :
    fromSphere z = WithLp.toLp 2 (fun i ↦ z i.succ / z 0) := by
  rw [fromSphere]

@[simp]
theorem fromSphere_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    fromSphere z i = z i.succ / z 0 := by
  rfl

@[simp]
theorem fromSphere_neg {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) :
    fromSphere (-z) = fromSphere z := by
  ext i
  simp [neg_div_neg_eq]

/-- Scaling by a nonzero scalar does not change `fromSphere z`. -/
theorem fromSphere_smul_of_ne_zero {n : ℕ} {t : ℝ} (ht : t ≠ 0)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    fromSphere (t • z) = fromSphere z := by
  ext i
  simp [mul_div_mul_left _ _ ht]

@[simp]
theorem fromSphere_affineLift {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fromSphere (affineLift x) = x := by
  ext i
  simp

@[simp]
theorem fromSphere_toSphere {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    fromSphere (toSphere x) = x := by
  rw [toSphere_def, fromSphere_smul_of_ne_zero (inv_ne_zero (norm_affineLift_pos x).ne'),
    fromSphere_affineLift]

/-- The radial hemisphere map `toSphere` is injective. -/
theorem injective_toSphere {n : ℕ} : Function.Injective (toSphere (n := n)) :=
  Function.LeftInverse.injective (fromSphere_toSphere (n := n))

/-- Any vector `z` with `z 0 ≠ 0` is reconstructed by scaling `affineLift (fromSphere z)` by
`z 0`. -/
theorem smul_affineLift_fromSphere {n : ℕ} {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z 0 ≠ 0) :
    z 0 • affineLift (fromSphere z) = z := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp
  · simp [mul_div_cancel₀ _ hz]

/-- On the upper open hemisphere `{z ∈ Sⁿ | 0 < z 0}`, `toSphere` is a right inverse to
`fromSphere`. -/
theorem toSphere_fromSphere_of_pos {n : ℕ} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hz0 : 0 < z 0) :
    toSphere (fromSphere z) = z := by
  have hrec := smul_affineLift_fromSphere hz0.ne'
  have hnorm : z 0 * ‖affineLift (fromSphere z)‖ = 1 := by
    have h1 := congrArg norm hrec
    rwa [norm_smul, Real.norm_of_nonneg hz0.le, mem_sphere_zero_iff_norm.mp hz] at h1
  have hinv : ‖affineLift (fromSphere z)‖⁻¹ = z 0 :=
    inv_eq_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_right hnorm)
  rw [toSphere_def, hinv, hrec]

/-- On the lower open hemisphere `{z ∈ Sⁿ | z 0 < 0}`, `-toSphere` is a right inverse to
`fromSphere`. -/
theorem neg_toSphere_fromSphere_of_neg {n : ℕ} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hz0 : z 0 < 0) :
    -toSphere (fromSphere z) = z := by
  have hneg : -z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    simpa [mem_sphere_zero_iff_norm] using hz
  have h := toSphere_fromSphere_of_pos hneg (by simpa using neg_pos.mpr hz0)
  rw [fromSphere_neg] at h
  exact neg_eq_iff_eq_neg.mpr h

/-- The affine chart map `fromSphere` is continuous on the open complement `{z | z 0 ≠ 0}`. -/
theorem continuousOn_fromSphere {n : ℕ} :
    ContinuousOn (fromSphere (n := n)) {z : EuclideanSpace ℝ (Fin (n + 1)) | z 0 ≠ 0} := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr fun i ↦
    (EuclideanSpace.proj i.succ).continuous.continuousOn.div
      (EuclideanSpace.proj (0 : Fin (n + 1))).continuous.continuousOn fun _ hz ↦ hz)

/-- The projective sphere lift of `K ⊆ ℝⁿ`: the set of unit vectors in `Sⁿ` proportional to
`(1, x)` for some `x ∈ K`. -/
def projSphereLift {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
    ∃ t : ℝ, ∃ x ∈ K, z = t • affineLift x}

theorem projSphereLift_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    projSphereLift K =
      {z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
        ∃ t : ℝ, ∃ x ∈ K, z = t • affineLift x} := by
  rw [projSphereLift]

/-- A point `z` lies in `projSphereLift K` iff `z ∈ Sⁿ`, `z 0 ≠ 0`, and `fromSphere z ∈ K`. -/
theorem mem_projSphereLift_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin (n + 1))} :
    z ∈ projSphereLift K ↔
      z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ∧ z 0 ≠ 0 ∧ fromSphere z ∈ K := by
  constructor
  · rintro ⟨hz, t, x, hx, rfl⟩
    have ht : t ≠ 0 := fun ht0 ↦ by
      rw [ht0, zero_smul, mem_sphere_zero_iff_norm, norm_zero] at hz
      exact zero_ne_one hz
    refine ⟨hz, by simpa using ht, ?_⟩
    rwa [fromSphere_smul_of_ne_zero ht, fromSphere_affineLift]
  · rintro ⟨hz, hz0, hmem⟩
    exact ⟨hz, z 0, fromSphere z, hmem, (smul_affineLift_fromSphere hz0).symm⟩

/-- `projSphereLift K` decomposes into the upper-hemisphere and lower-hemisphere images of `K`. -/
theorem projSphereLift_eq_union {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    projSphereLift K = toSphere '' K ∪ (fun x ↦ -toSphere x) '' K := by
  ext z
  rw [mem_projSphereLift_iff, mem_union]
  constructor
  · rintro ⟨hz, hz0, hmem⟩
    rcases lt_or_gt_of_ne hz0 with hlt | hgt
    · exact Or.inr ⟨fromSphere z, hmem, neg_toSphere_fromSphere_of_neg hz hlt⟩
    · exact Or.inl ⟨fromSphere z, hmem, toSphere_fromSphere_of_pos hz hgt⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨toSphere_mem_sphere x, (toSphere_apply_zero_pos x).ne', by simpa using hx⟩
    · refine ⟨by simp, ?_, ?_⟩
      · simpa using (toSphere_apply_zero_pos x).ne'
      · simpa [fromSphere_neg] using hx

/-- Every point of `projSphereLift K` lies on the unit sphere. -/
theorem projSphereLift_subset_sphere {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    projSphereLift K ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  fun _ hz ↦ hz.1

@[simp]
theorem projSphereLift_empty {n : ℕ} :
    projSphereLift (∅ : Set (EuclideanSpace ℝ (Fin n))) = ∅ := by
  simp [projSphereLift_eq_union]

/-- `projSphereLift` is monotone with respect to set inclusion. -/
theorem projSphereLift_mono {n : ℕ} {K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))} (h : K₁ ⊆ K₂) :
    projSphereLift K₁ ⊆ projSphereLift K₂ := fun _ hz ↦
  mem_projSphereLift_iff.mpr
    ⟨(mem_projSphereLift_iff.mp hz).1, (mem_projSphereLift_iff.mp hz).2.1,
      h (mem_projSphereLift_iff.mp hz).2.2⟩

/-- For `x ∈ K`, the upper-hemisphere lift `toSphere x` belongs to `projSphereLift K`. -/
theorem toSphere_mem_projSphereLift {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) :
    toSphere x ∈ projSphereLift K := by
  rw [projSphereLift_eq_union]
  exact Or.inl ⟨x, hx, rfl⟩

@[simp]
theorem neg_mem_projSphereLift_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin (n + 1))} :
    -z ∈ projSphereLift K ↔ z ∈ projSphereLift K := by
  simp [mem_projSphereLift_iff]

@[simp]
theorem projSphereLift_nonempty_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} :
    (projSphereLift K).Nonempty ↔ K.Nonempty :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨fromSphere z, (mem_projSphereLift_iff.mp hz).2.2⟩,
    fun ⟨x, hx⟩ ↦ ⟨toSphere x, toSphere_mem_projSphereLift hx⟩⟩

/-- The projective sphere closure of `K ⊆ ℝⁿ`: the closure of `projSphereLift K` in `ℝⁿ⁺¹`. -/
def projSphereClosure {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  closure (projSphereLift K)

theorem projSphereClosure_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    projSphereClosure K = closure (projSphereLift K) := by
  rw [projSphereClosure]

/-- `projSphereLift K` is contained in `projSphereClosure K`. -/
theorem projSphereLift_subset_projSphereClosure {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    projSphereLift K ⊆ projSphereClosure K :=
  subset_closure

/-- `projSphereClosure K` is contained in the unit sphere `Sⁿ`. -/
theorem projSphereClosure_subset_sphere {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    projSphereClosure K ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  closure_minimal (projSphereLift_subset_sphere K) isClosed_sphere

/-- `projSphereClosure K` is closed. -/
theorem isClosed_projSphereClosure {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsClosed (projSphereClosure K) :=
  isClosed_closure

/-- `projSphereClosure K` is compact, being a closed subset of the compact Euclidean unit
sphere. -/
theorem isCompact_projSphereClosure {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsCompact (projSphereClosure K) :=
  (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).of_isClosed_subset
    (isClosed_projSphereClosure K) (projSphereClosure_subset_sphere K)

@[simp]
theorem projSphereClosure_empty {n : ℕ} :
    projSphereClosure (∅ : Set (EuclideanSpace ℝ (Fin n))) = ∅ := by
  simp [projSphereClosure_def]

/-- `projSphereClosure` is monotone with respect to set inclusion. -/
theorem projSphereClosure_mono {n : ℕ} {K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))} (h : K₁ ⊆ K₂) :
    projSphereClosure K₁ ⊆ projSphereClosure K₂ :=
  closure_mono (projSphereLift_mono h)

@[simp]
theorem projSphereClosure_closure {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    projSphereClosure (closure K) = projSphereClosure K := by
  refine subset_antisymm ?_ (projSphereClosure_mono subset_closure)
  rw [projSphereClosure_def]
  refine closure_minimal ?_ (isClosed_projSphereClosure K)
  rw [projSphereLift_eq_union, union_subset_iff]
  exact ⟨(image_closure_subset_closure_image continuous_toSphere).trans
      (closure_mono fun _ ⟨x, hx, hy⟩ ↦ hy ▸ toSphere_mem_projSphereLift hx),
    (image_closure_subset_closure_image continuous_toSphere.neg).trans
      (closure_mono fun _ ⟨x, hx, hy⟩ ↦
        hy ▸ neg_mem_projSphereLift_iff.mpr (toSphere_mem_projSphereLift hx))⟩

/-- The projective sphere closure of `Set.univ` is the entire unit sphere `Sⁿ`. -/
@[simp]
theorem projSphereClosure_univ {n : ℕ} :
    projSphereClosure (Set.univ : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  refine subset_antisymm (projSphereClosure_subset_sphere Set.univ) fun z hz ↦ ?_
  by_cases hz0 : z 0 ≠ 0
  · exact subset_closure (mem_projSphereLift_iff.mpr ⟨hz, hz0, trivial⟩)
  · push Not at hz0
    let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := affineLift (0 : EuclideanSpace ℝ (Fin n))
    let w : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦ z + ((k + 1 : ℝ)⁻¹) • e₀
    let u : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦ ‖w k‖⁻¹ • w k
    have hw0 : ∀ k : ℕ, 0 < w k 0 := fun k ↦ by
      simpa [w, e₀, hz0] using inv_pos.mpr (show (0 : ℝ) < (k + 1 : ℝ) by positivity)
    have hwne : ∀ k : ℕ, w k ≠ 0 := fun k hk ↦ by
      have := hw0 k
      simp [hk] at this
    have hu_mem : ∀ k : ℕ, u k ∈ projSphereLift (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
      fun k ↦ mem_projSphereLift_iff.mpr
        ⟨mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (hwne k)),
          by simpa [u] using (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hwne k))) (hw0 k)).ne',
          trivial⟩
    have hw_tendsto : Tendsto w atTop (𝓝 z) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [w] using tendsto_const_nhds.add (hinv.smul_const e₀)
    have hnorm_z : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hu_tendsto : Tendsto u atTop (𝓝 z) := by
      have hnorm_inv : Tendsto (fun k : ℕ ↦ ‖w k‖⁻¹) atTop (𝓝 (1 : ℝ)) := by
        simpa [hnorm_z] using hw_tendsto.norm.inv₀ (by rw [hnorm_z]; exact one_ne_zero)
      simpa [u] using hnorm_inv.smul hw_tendsto
    exact mem_closure_of_tendsto hu_tendsto (Eventually.of_forall hu_mem)

/-- For `x ∈ K`, the upper-hemisphere lift `toSphere x` belongs to `projSphereClosure K`. -/
theorem toSphere_mem_projSphereClosure {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) :
    toSphere x ∈ projSphereClosure K :=
  subset_closure (toSphere_mem_projSphereLift hx)

@[simp]
theorem neg_mem_projSphereClosure_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin (n + 1))} :
    -z ∈ projSphereClosure K ↔ z ∈ projSphereClosure K := by
  have hhalf : ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
      w ∈ projSphereClosure K → -w ∈ projSphereClosure K := by
    intro w hw
    have hsub := image_closure_subset_closure_image (f := Neg.neg) continuous_neg ⟨w, hw, rfl⟩
    have himg : (Neg.neg) '' projSphereLift K = projSphereLift K := by
      ext y
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ neg_mem_projSphereLift_iff.mpr hx,
        fun hy ↦ ⟨-y, neg_mem_projSphereLift_iff.mpr hy, neg_neg y⟩⟩
    rwa [himg] at hsub
  exact ⟨fun h ↦ by simpa using hhalf (-z) h, hhalf z⟩

@[simp]
theorem projSphereClosure_nonempty_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} :
    (projSphereClosure K).Nonempty ↔ K.Nonempty := by
  rw [projSphereClosure_def, closure_nonempty_iff, projSphereLift_nonempty_iff]

/-- For every open set `U ⊆ ℝⁿ`, there exists an open cone `W ⊆ ℝⁿ⁺¹` (namely
`{z | z 0 ≠ 0 ∧ fromSphere z ∈ U}`) whose intersection with the unit sphere has closure
`projSphereClosure (closure U)` and is nonempty iff `U` is nonempty. -/
theorem exists_isOpen_closure_inter_sphere_eq_projSphereClosure {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    ∃ W : Set (EuclideanSpace ℝ (Fin (n + 1))), IsOpen W ∧
      projSphereClosure (closure U) =
        closure (W ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      ((W ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).Nonempty ↔ U.Nonempty) := by
  let V : Set (EuclideanSpace ℝ (Fin (n + 1))) := {z | z 0 ≠ 0}
  have hV : IsOpen V := isOpen_ne.preimage (EuclideanSpace.proj (0 : Fin (n + 1))).continuous
  have hinter : V ∩ fromSphere ⁻¹' U ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =
      projSphereLift U := by
    ext z
    rw [mem_projSphereLift_iff]
    simp [V, and_comm]
  refine ⟨V ∩ fromSphere ⁻¹' U, continuousOn_fromSphere.isOpen_inter_preimage hV hU, ?_, ?_⟩
  · rw [hinter, projSphereClosure_closure, projSphereClosure_def]
  · rw [hinter, projSphereLift_nonempty_iff]

/-- Evaluating a real multivariate polynomial is continuous on `EuclideanSpace ℝ σ`. -/
theorem continuous_eval_euclideanSpace {σ : Type*} (p : MvPolynomial σ ℝ) :
    Continuous fun z : EuclideanSpace ℝ σ ↦ eval (fun i ↦ z i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact Continuous.add hp hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact Continuous.mul hp (EuclideanSpace.proj i).continuous

/-- Evaluating `projHomogenize n m p` at `affineLift x` equals `eval (fun i ↦ x i) p`. -/
theorem eval_projHomogenize_affineLift {n m : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ m) (x : EuclideanSpace ℝ (Fin n)) :
    eval (fun i ↦ affineLift x i) (projHomogenize n m p) = eval (fun i ↦ x i) p := by
  have hcoord : (fun i ↦ affineLift x i) = Fin.cons (1 : ℝ) (fun i ↦ x i) := by
    ext j
    exact Fin.cases (affineLift_apply_zero x) (affineLift_apply_succ x) j
  rw [hcoord, eval_projHomogenize_cons_one hp]

/-- Evaluating `projHomogenize n m p` at `toSphere x` scales `eval (fun i ↦ x i) p` by
`‖affineLift x‖⁻¹ ^ m`. -/
theorem eval_projHomogenize_toSphere {n m : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ m) (x : EuclideanSpace ℝ (Fin n)) :
    eval (fun i ↦ toSphere x i) (projHomogenize n m p) =
      ‖affineLift x‖⁻¹ ^ m * eval (fun i ↦ x i) p := by
  have hcoord : (fun i ↦ toSphere x i) = ‖affineLift x‖⁻¹ • (fun i ↦ affineLift x i) := by
    ext j
    simp [toSphere_def]
  rw [hcoord, (isHomogeneous_projHomogenize n m p).eval_smul,
    eval_projHomogenize_affineLift hp]

/-- **Even-degree nonnegativity transfer**: a real polynomial `p` of total degree at most `2 * d`
is nonnegative on `K ⊆ ℝⁿ` if and only if its degree-`2 * d` projective homogenization is
nonnegative on `projSphereClosure K`. -/
theorem forall_eval_nonneg_iff_projSphereClosure {n d : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) (p : restrictTotalDegree (Fin n) ℝ (2 * d)) :
    (∀ x ∈ K, 0 ≤ eval (fun i ↦ x i) p.1) ↔
      ∀ z ∈ projSphereClosure K,
        0 ≤ eval (fun i ↦ z i) (projHomogenizeLinearEquiv ℝ n (2 * d) p).1 := by
  have hp : p.1.totalDegree ≤ 2 * d := (mem_restrictTotalDegree (Fin n) (2 * d) p.1).mp p.2
  simp only [coe_projHomogenizeLinearEquiv_apply]
  constructor
  · intro h
    have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin (n + 1)) |
        0 ≤ eval (fun i ↦ z i) (projHomogenize n (2 * d) p.1)} :=
      isClosed_le continuous_const (continuous_eval_euclideanSpace (projHomogenize n (2 * d) p.1))
    refine closure_minimal ?_ hclosed
    rintro z ⟨_, t, x, hx, rfl⟩
    have hcoord : (fun i ↦ (t • affineLift x) i) = t • (fun i ↦ affineLift x i) := by
      ext j
      simp
    rw [mem_ofPred_eq, hcoord, (isHomogeneous_projHomogenize n (2 * d) p.1).eval_smul,
      eval_projHomogenize_affineLift hp, pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg t) d) (h x hx)
  · intro h x hx
    have hz := h (toSphere x) (toSphere_mem_projSphereClosure hx)
    rw [eval_projHomogenize_toSphere hp] at hz
    exact nonneg_of_mul_nonneg_right hz (pow_pos (inv_pos.mpr (norm_affineLift_pos x)) _)

end ProjectiveSphereClosure

/-! ### Spherical hypersurface zero-set nullity -/

section SphericalZeroSetNullity

open MeasureTheory Metric Set

/-- The zero locus in `EuclideanSpace ℝ σ` of a nonzero real multivariate polynomial has zero
Lebesgue measure. -/
theorem volume_euclideanSpace_setOf_eval_eq_zero {σ : Type*} [Fintype σ]
    {p : MvPolynomial σ ℝ} (hp : p ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ σ))
      {z : EuclideanSpace ℝ σ | eval (fun i ↦ z i) p = 0} = 0 := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp σ
  have hpre : ((MeasurableEquiv.toLp 2 (σ → ℝ)).symm ⁻¹' {x : σ → ℝ | eval x p = 0}) =
      {z : EuclideanSpace ℝ σ | eval (fun i ↦ z i) p = 0} := rfl
  rw [← hpre, hmp.measure_preimage_equiv]
  exact volume_setOfPred_eval_eq_zero p hp

/-- The zero locus on the Euclidean unit sphere of a nonzero homogeneous real polynomial has
zero surface measure `volume.toSphere`. -/
theorem toSphere_volume_setOf_eval_eq_zero {σ : Type*} [Fintype σ] {m : ℕ}
    {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous m) (hp0 : p ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ σ)).toSphere
      {u : Metric.sphere (0 : EuclideanSpace ℝ σ) 1 |
        eval (fun i ↦ (u : EuclideanSpace ℝ σ) i) p = 0} = 0 := by
  have hae : ∀ᵐ z : EuclideanSpace ℝ σ ∂volume, eval (fun i ↦ z i) p ≠ 0 := by
    rw [ae_iff]
    simpa only [Classical.not_not] using volume_euclideanSpace_setOf_eval_eq_zero hp0
  have hray := (volume : Measure (EuclideanSpace ℝ σ)).ae_toSphere_ae_Ioi_of_ae hae
  rw [← compl_mem_ae_iff]
  filter_upwards [hray] with u hu
  have hres : ∀ᵐ t : ℝ ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ)),
      eval (fun i ↦ (t • (u : EuclideanSpace ℝ σ)) i) p ≠ 0 :=
    (ae_restrict_iff' measurableSet_Ioi).mpr hu
  have : (ae ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))).NeBot := by
    rw [ae_neBot, ne_eq, Measure.restrict_eq_zero, Real.volume_Ioi]
    exact ENNReal.top_ne_zero
  obtain ⟨t, ht⟩ := hres.exists
  intro hu0
  apply ht
  have hcoord : (fun i ↦ (t • (u : EuclideanSpace ℝ σ)) i) =
      t • (fun i ↦ (u : EuclideanSpace ℝ σ) i) := by
    ext i
    simp
  rw [hcoord, hp.eval_smul, hu0, mul_zero]

/-- **Spherical hypersurface zero-set nullity**: the zero locus on the Euclidean unit sphere of
a nonzero homogeneous real polynomial has zero uniform sphere measure. -/
theorem uniformSphereMeasure_setOf_eval_eq_zero {σ : Type*} [Fintype σ] {m : ℕ}
    {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous m) (hp0 : p ≠ 0) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ σ)
      {u : Metric.sphere (0 : EuclideanSpace ℝ σ) 1 |
        eval (fun i ↦ (u : EuclideanSpace ℝ σ) i) p = 0} = 0 := by
  rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul,
    toSphere_volume_setOf_eval_eq_zero hp hp0, mul_zero]

/-- Ambient pushforward version of `uniformSphereMeasure_setOf_eval_eq_zero`: pushing the
uniform sphere measure forward along `Subtype.val : sphere 0 1 → EuclideanSpace ℝ σ` assigns
measure zero to the zero locus of any nonzero homogeneous real polynomial. -/
theorem map_val_uniformSphereMeasure_setOf_eval_eq_zero {σ : Type*} [Fintype σ] {m : ℕ}
    {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous m) (hp0 : p ≠ 0) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ σ)).map Subtype.val
      {z : EuclideanSpace ℝ σ | eval (fun i ↦ z i) p = 0} = 0 := by
  have hmeas : MeasurableSet {z : EuclideanSpace ℝ σ | eval (fun i ↦ z i) p = 0} :=
    (continuous_eval_euclideanSpace p).measurable (measurableSet_singleton 0)
  rw [Measure.map_apply continuous_subtype_val.measurable hmeas]
  exact uniformSphereMeasure_setOf_eval_eq_zero hp hp0

end SphericalZeroSetNullity

/-! ### Nontrivial witnesses -/

section Witnesses

open Metric Set

/-- Concrete degree-`2` homogenization witness over `ℤ` in two variables:
`projHomogenize 2 2 (X 0 + 1) = X 1 * X 0 + X 0 ^ 2`. -/
theorem projHomogenize_X_zero_add_one_fin_two :
    projHomogenize (R := ℤ) 2 2 (X 0 + 1) = X 1 * X 0 + X 0 ^ 2 := by
  rw [projHomogenize_add, projHomogenize_X (by omega : 1 ≤ 2), projHomogenize_one]
  simp

/-- Non-vacuity witness for `projSphereClosure` on the closed halfspace `{x | 1 ≤ x 0}` in `ℝ²`. -/
theorem exists_mem_projSphereClosure_halfspace :
    ∃ z : EuclideanSpace ℝ (Fin 3),
      z ∈ projSphereClosure {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0} := by
  refine ⟨toSphere (EuclideanSpace.single 0 1), toSphere_mem_projSphereClosure ?_⟩
  simp

/-- Non-tautology witness: on `ℝ²`, the projective sphere closure of the halfspace `{x | 1 ≤ x 0}`
omits the north pole `toSphere 0 ∈ S²`. -/
theorem exists_mem_sphere_notMem_projSphereClosure_halfspace :
    ∃ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      z ∉ projSphereClosure {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0} := by
  refine ⟨toSphere (0 : EuclideanSpace ℝ (Fin 2)), toSphere_mem_sphere 0, ?_⟩
  let W : Set (EuclideanSpace ℝ (Fin 3)) :=
    {z | z 0 ≠ 0} ∩ fromSphere ⁻¹' {x : EuclideanSpace ℝ (Fin 2) | x 0 < 1}
  have hV : IsOpen {z : EuclideanSpace ℝ (Fin 3) | z 0 ≠ 0} :=
    isOpen_ne.preimage (EuclideanSpace.proj (0 : Fin 3)).continuous
  have hU : IsOpen {x : EuclideanSpace ℝ (Fin 2) | x 0 < 1} :=
    isOpen_Iio.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hW : IsOpen W := continuousOn_fromSphere.isOpen_inter_preimage hV hU
  have hmem : toSphere (0 : EuclideanSpace ℝ (Fin 2)) ∈ W := by
    refine ⟨(toSphere_apply_zero_pos 0).ne', ?_⟩
    rw [mem_preimage, fromSphere_toSphere]
    simp
  intro hcl
  obtain ⟨y, hyW, hylift⟩ := mem_closure_iff.mp hcl W hW hmem
  have hlt : (fromSphere y) 0 < 1 := hyW.2
  have hle : 1 ≤ (fromSphere y) 0 := (mem_projSphereLift_iff.mp hylift).2.2
  linarith

/-- Positive witness for spherical zero-set nullity on `ℝ²`: the linear homogeneous form `X 0`
has uniform sphere measure zero on `S¹`. -/
theorem uniformSphereMeasure_setOf_eval_X_zero_eq_zero :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        eval (fun i ↦ (u : EuclideanSpace ℝ (Fin 2)) i) (X 0 : MvPolynomial (Fin 2) ℝ) = 0} = 0 :=
  uniformSphereMeasure_setOf_eval_eq_zero (isHomogeneous_X ℝ (0 : Fin 2)) (X_ne_zero 0)

/-- Sharpness witness showing homogeneity cannot be dropped from
`uniformSphereMeasure_setOf_eval_eq_zero`: the nonzero inhomogeneous polynomial
`normSq (Fin 2) ℝ - 1` vanishes identically on `S¹`, so its zero locus has uniform sphere
measure `1`. -/
theorem uniformSphereMeasure_setOf_eval_normSq_sub_one_eq_one :
    (normSq (Fin 2) ℝ - 1 : MvPolynomial (Fin 2) ℝ) ≠ 0 ∧
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          eval (fun i ↦ (u : EuclideanSpace ℝ (Fin 2)) i)
            (normSq (Fin 2) ℝ - 1 : MvPolynomial (Fin 2) ℝ) = 0} = 1 := by
  constructor
  · intro h
    have h0 := congrArg (eval (0 : Fin 2 → ℝ)) h
    rw [map_sub, map_one, eval_normSq] at h0
    simp at h0
  · have huniv : {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        eval (fun i ↦ (u : EuclideanSpace ℝ (Fin 2)) i)
          (normSq (Fin 2) ℝ - 1 : MvPolynomial (Fin 2) ℝ) = 0} = Set.univ := by
      ext u
      simp only [mem_ofPred_eq, mem_univ, map_sub, map_one, eval_normSq,
        ← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.mp u.2, one_pow, sub_self]
    rw [huniv, MeasureTheory.measure_univ]

end Witnesses

end MvPolynomial
