module

public import SingleResidueQuartic.UpperBound
import Mathlib.Topology.Order.IntermediateValue

/-! The sign-changing-subinterval clause of Proposition 2.1.
Each interval gives a distinct interior zero by the intermediate value
theorem. The existing multiplicity bound counts each such zero at
least once. No finiteness assumption on the collection is necessary. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Set Filter
open scoped Topology

/-- Closed sign-changing subintervals with pairwise disjoint interiors,
including intervals sharing endpoints. The index family itself must be
finite, and its cardinality satisfies the literal bound of Proposition 2.1. -/
theorem signChanging_subinterval_count_le_residue_degree_product
    {P Q S H : PlanePolynomial} {μ : ℂ} {c : ℝ}
    {z : ℝ → Plane} {u M : ℝ → ℝ} {J I : Set ℝ}
    (hH : conjugatePolynomial H = H) (hJ : IsOpen J) (hJconn : IsPreconnected J)
    (hz : AnalyticOnNhd ℝ z J) (hu : AnalyticOnNhd ℝ u J) (hupos : ∀ t ∈ J, 0 < u t)
    (hmark : ∀ t : ℝ, t ∈ J → evalPlane S (z t) = 0 ∧ evalPlane H (z t) = (t : ℂ) ∧
      evalPlane (polynomialDenominator S H) (z t) ≠ 0)
    (hM : Set.EqOn M (fun t => u t *
      realResidueLevel (normalizedNumerator μ P Q H) (polynomialDenominator S H) c (z t)) J)
    (hMne : ∃ t ∈ J, M t ≠ 0) (hI : I ⊆ J)
    {ι : Type*} (a c' : ι → ℝ) (hab : ∀ i, a i ≤ c' i)
    (hsub : ∀ i, Icc (a i) (c' i) ⊆ I)
    (hdis : Pairwise (fun i j => Disjoint (Ioo (a i) (c' i)) (Ioo (a j) (c' j))))
    (hsign : ∀ i, (M (a i) < 0 ∧ 0 < M (c' i)) ∨ (0 < M (a i) ∧ M (c' i) < 0)) :
    Finite ι ∧ Nat.card ι ≤
      2 * S.totalDegree ^ 2 * H.totalDegree * residueDegreeBudget P Q S H := by
  have hMa : AnalyticOnNhd ℝ M J := by
    intro t ht
    have hnear : ∀ᶠ w in 𝓝 t, w ∈ J := hJ.mem_nhds ht
    exact ((hu t ht).fun_mul (analyticAt_realResidueLevel (hz t ht) (hmark t ht).2.2)).congr
      (hnear.mono fun _ hs => (hM hs).symm)
  have existsZero (i : ι) : ∃ t ∈ Ioo (a i) (c' i), M t = 0 := by
    have hcont : ContinuousOn M (Icc (a i) (c' i)) :=
      fun t ht => (hMa t (hI (hsub i ht))).continuousAt.continuousWithinAt
    have hzero : (0 : ℝ) ∈ M '' Icc (a i) (c' i) := by
      rcases hsign i with h | h
      · exact intermediate_value_Icc (hab i) hcont ⟨h.1.le,h.2.le⟩
      · exact intermediate_value_Icc' (hab i) hcont ⟨h.2.le,h.1.le⟩
    obtain ⟨t,ht,ht0⟩ := hzero
    have hends : M (a i) ≠ 0 ∧ M (c' i) ≠ 0 := by
      rcases hsign i with h | h
      · exact ⟨h.1.ne,h.2.ne'⟩
      · exact ⟨h.1.ne',h.2.ne⟩
    exact ⟨t,⟨lt_of_le_of_ne ht.1 (fun h => hends.1 ((congrArg M h).trans ht0)),
      lt_of_le_of_ne ht.2 (fun h => hends.2 ((congrArg M h).symm.trans ht0))⟩,ht0⟩
  choose x hx hx0 using existsZero
  let Z := {t ∈ I | M t = 0}
  let f : ι → Z := fun i => ⟨x i,hsub i (Ioo_subset_Icc_self (hx i)),hx0 i⟩
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hn
    have he : x i = x j := congrArg Subtype.val h
    have hj : x i ∈ Ioo (a j) (c' j) := he.symm ▸ hx j
    exact (Set.disjoint_left.mp (hdis hn) (hx i) hj)
  obtain ⟨hfinite,hbound⟩ := real_zeroOrder_sum_le_residue_degree_product
    hH hJ hJconn hz hu hupos hmark hM hMne I hI
  have hZ : Z.Finite := hfinite
  let _ : Fintype Z := hZ.fintype
  have hi : Finite ι := Finite.of_injective f hinj
  have hpos (t : ℝ) (ht : t ∈ Z) : 1 ≤ analyticOrderNatAt M t := by
    obtain ⟨s,hs,hs0⟩ := hMne
    have hnt := hMa.analyticOrderAt_ne_top_of_isPreconnected hJconn hs (hI ht.1)
      (((hMa s hs).analyticOrderAt_eq_zero.mpr hs0).trans_ne (by simp))
    have hn := (hMa t (hI ht.1)).analyticOrderAt_ne_zero.mpr ht.2
    refine Nat.one_le_iff_ne_zero.mpr fun he => hn ?_
    rw [← Nat.cast_analyticOrderNatAt hnt,he,Nat.cast_zero]
  refine ⟨hi,(Nat.card_le_card_of_injective f hinj).trans ?_⟩
  rw [Nat.card_eq_card_finite_toFinset hZ]
  have hcard : hZ.toFinset.card ≤ ∑ t ∈ hZ.toFinset, analyticOrderNatAt M t := by
    simpa using Finset.sum_le_sum (s := hZ.toFinset) fun t ht => hpos t (by simpa using ht)
  exact hcard.trans (by simpa only [← finsum_mem_eq_finite_toFinset_sum _ hZ] using hbound)

end SingleResidueQuartic
