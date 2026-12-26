module

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.AlgebraicGeometry.AffineSpace.AffineBezout
import PaperLib.AlgebraicGeometry.ProjectiveSpace.IsolatedZeroJacobian
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! Euclidean isolation of a complex affine zero implies the minimal-prime
condition used by PaperLib. The argument never restricts the rest of the zero locus. -/

public section

namespace SingleResidueQuartic.AffineIsolation

open Filter MvPolynomial PaperLib.AlgebraicGeometry
open scoped Topology

/-- If a smaller prime lay below the point ideal, its zero locus would supply
another common zero in every ball about the point. -/
theorem vanishingIdeal_mem_minimalPrimes_of_euclidean {n : ℕ} {ι : Type*}
    {F : ι → MvPolynomial (Fin n) ℂ} {a : Fin n → ℂ} (ha : ∀ i, eval a (F i) = 0)
    (hiso : ∀ᶠ x in 𝓝 a, (∀ i, eval x (F i) = 0) → x = a) :
    vanishingIdeal ℂ {a} ∈ (Ideal.span (Set.range F)).minimalPrimes := by
  refine ⟨⟨inferInstance, Ideal.span_le.mpr ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (mem_vanishingIdeal_singleton_iff a (F i)).2 (by simpa only [aeval_eq_eval] using ha i)
  · intro P hP hPa
    by_contra hnot
    have hlt : P < vanishingIdeal ℂ {a} := lt_of_le_not_ge hPa hnot
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hiso
    obtain ⟨x, hx, hne, hdist⟩ := exists_mem_ball_ne_zeroLocus_of_prime_lt P hP.1 a hlt hε
    refine hne (hball x (Metric.mem_ball.mpr hdist) fun i => ?_)
    simpa only [aeval_eq_eval] using hx (F i) (hP.2 (Ideal.subset_span (Set.mem_range_self i)))

/-- In a square system the minimality result gives PaperLib's isolated-zero predicate. -/
theorem isIsolatedZero_of_euclidean {n : ℕ} {F : Fin n → MvPolynomial (Fin n) ℂ}
    {a : Fin n → ℂ} (ha : ∀ i, eval a (F i) = 0)
    (hiso : ∀ᶠ x in 𝓝 a, (∀ i, eval x (F i) = 0) → x = a) :
    AffineSpace.IsIsolatedZero ℂ F a :=
  (AffineSpace.isIsolatedZero_iff ℂ F a).2
    ⟨ha, vanishingIdeal_mem_minimalPrimes_of_euclidean ha hiso⟩

/-- Affine Bézout bounds any finite collection of distinct Euclidean-isolated
complex common zeros. In particular zero degree bounds are allowed. -/
theorem card_le_prod_totalDegree_of_euclidean {n : ℕ}
    (F : Fin n → MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ) (hd : ∀ i, (F i).totalDegree ≤ d i)
    (T : Finset (Fin n → ℂ)) (hT : ∀ a ∈ T, (∀ i, eval a (F i) = 0) ∧
      ∀ᶠ x in 𝓝 a, (∀ i, eval x (F i) = 0) → x = a) :
    T.card ≤ ∏ i, d i :=
  AffineSpace.card_le_prod_totalDegree_of_isIsolatedZero F d hd T
    (fun a ha => isIsolatedZero_of_euclidean (hT a ha).1 (hT a ha).2)

end SingleResidueQuartic.AffineIsolation
