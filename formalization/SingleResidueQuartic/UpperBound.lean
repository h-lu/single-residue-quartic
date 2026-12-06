module

public import SingleResidueQuartic.PairedBezout
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring

/-! The multiplicity bound for the residue representation in §2.
No first-return or nonvanishing-residue hypothesis enters this count. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Filter MvPolynomial
open scoped Topology

/-- The common physical degree bound for `U` and `V`.
Lean takes the total degree of the zero polynomial to be zero. -/
def residueDegreeBudget (P Q S H : PlanePolynomial) : ℕ :=
  max (max P.totalDegree Q.totalDegree + (H.totalDegree - 1))
    ((S.totalDegree - 1) + (H.totalDegree - 1))

/-- Neither the denominator nor the energy can be constant at a transverse mark. -/
theorem totalDegree_pos_of_transverse {S H : PlanePolynomial} {w : Plane}
    (hV : evalPlane (polynomialDenominator S H) w ≠ 0) :
    0 < S.totalDegree ∧ 0 < H.totalDegree := by
  constructor
  · by_contra! hp
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp)] at hV
    simp [polynomialDenominator, evalPlane] at hV
  · by_contra! hk
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hk)] at hV
    simp [polynomialDenominator, evalPlane] at hV

/-- With positive denominator and energy degrees, this is exactly the
paper's `max(d₀ + k − 1, p + k − 2)`. -/
theorem residueDegreeBudget_eq_paper (P Q S H : PlanePolynomial)
    (hp : 0 < S.totalDegree) (hk : 0 < H.totalDegree) :
    residueDegreeBudget P Q S H =
      max (max P.totalDegree Q.totalDegree + H.totalDegree - 1)
        (S.totalDegree + H.totalDegree - 2) := by
  unfold residueDegreeBudget
  have hU : max P.totalDegree Q.totalDegree + (H.totalDegree - 1) =
      max P.totalDegree Q.totalDegree + H.totalDegree - 1 := by omega
  have hV : (S.totalDegree - 1) + (H.totalDegree - 1) =
      S.totalDegree + H.totalDegree - 2 := by omega
  rw [hU, hV]

theorem residue_degree_product_le_four {P Q S H : PlanePolynomial} {D : ℕ}
    (hP : P.totalDegree ≤ D) (hQ : Q.totalDegree ≤ D) (hS : S.totalDegree ≤ D)
    (hH : H.totalDegree ≤ D + 1) :
    2 * S.totalDegree ^ 2 * H.totalDegree * residueDegreeBudget P Q S H ≤
      4 * D ^ 3 * (D + 1) := by
  have hk : H.totalDegree - 1 ≤ D := by omega
  have hr : residueDegreeBudget P Q S H ≤ 2 * D := by
    unfold residueDegreeBudget
    have hPQ := max_le hP hQ
    have hp : S.totalDegree - 1 ≤ D := (Nat.sub_le ..).trans hS
    omega
  calc
    _ ≤ 2 * D ^ 2 * (D + 1) * (2 * D) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hS 2)) hH) hr
    _ = _ := by ring

section RealCounting

variable {P Q S H : PlanePolynomial} {μ : ℂ} {c : ℝ}
  {z : ℝ → Plane} {u M : ℝ → ℝ} {J : Set ℝ}
  (hH : conjugatePolynomial H = H) (hJ : IsOpen J) (hJconn : IsPreconnected J)
  (hz : AnalyticOnNhd ℝ z J) (hu : AnalyticOnNhd ℝ u J) (hupos : ∀ t ∈ J, 0 < u t)
  (hmark : ∀ t : ℝ, t ∈ J → evalPlane S (z t) = 0 ∧ evalPlane H (z t) = (t : ℂ) ∧
    evalPlane (polynomialDenominator S H) (z t) ≠ 0)
  (hM : Set.EqOn M (fun t => u t *
    realResidueLevel (normalizedNumerator μ P Q H) (polynomialDenominator S H) c (z t)) J)
  (hMne : ∃ t ∈ J, M t ≠ 0)

include hupos hM hMne in
/-- An identically zero residue numerator (in particular `P = Q = 0`)
gives no zeros in a nonidentically zero representation. -/
theorem zeroFree_on_of_zero_normalizedNumerator (hU : normalizedNumerator μ P Q H = 0) :
    ∀ t ∈ J, M t ≠ 0 := by
  have hval (t : ℝ) (ht : t ∈ J) : M t = u t * (-c) := by
    simpa [hU, realResidueLevel, evalPlane] using hM ht
  obtain ⟨b, hb, hb0⟩ := hMne
  have hc : c ≠ 0 := by
    intro hc
    exact hb0 (by simp [hval b hb, hc])
  intro t ht
  rw [hval t ht]
  exact mul_ne_zero (hupos t ht).ne' (neg_ne_zero.mpr hc)

include hH hJ hJconn hz hu hupos hmark hM hMne

/-- The exact `2p²kr` bound for the sum of orders at any finite collection
of distinct zeros of the real residue representation. -/
theorem sum_real_order_le_residue_degree_product (s : Finset ℝ)
    (hs : ∀ t ∈ s, t ∈ J ∧ M t = 0) :
    (∑ t ∈ s, analyticOrderNatAt M t) ≤
      2 * S.totalDegree ^ 2 * H.totalDegree * residueDegreeBudget P Q S H := by
  let U := normalizedNumerator μ P Q H
  let V := polynomialDenominator S H
  let L := pairedLevel U V c
  let r := residueDegreeBudget P Q S H
  obtain ⟨hU, hV⟩ := polynomial_residue_degree_bounds P Q S H
  have hL : L.totalDegree ≤ 2 * r := pairedLevel_degree_le c
    ((normalizedNumerator_degree_le μ P Q H).trans (hU.trans (le_max_left _ _)))
    (hV.trans (le_max_right _ _))
  choose G hreal hord hfinite using fun i : s =>
    exists_pairedLevel_at_energy hH hJ hJconn (hs i i.property).1 hz hu hupos hmark hM hMne
  have hzero (i : s) : evalPaired L (z i, star (z i)) = 0 := by
    have hi := hs i i.property
    have heq := pairedLevel_eq_displacement_div U V c (z i) (hmark i hi.1).2.2
      (hupos i hi.1).ne' (hM hi.1)
    simpa [L, hi.2] using heq
  have hinj : Function.Injective (fun i : s => ((i : ℝ) : ℂ)) :=
    Complex.ofReal_injective.comp Subtype.val_injective
  have hbound := sum_paired_order_le_degree_product hinj G L hL hzero
    (fun i => (hord i).trans_ne (hfinite i))
  have hsum : (∑ i : s, analyticOrderNatAt (evalPaired L ∘ (G i).toFun) ((i : ℝ) : ℂ)) =
      ∑ t ∈ s, analyticOrderNatAt M t := by
    calc
      _ = ∑ i : s, analyticOrderNatAt M (i : ℝ) :=
        Finset.sum_congr rfl (fun i _ => congrArg ENat.toNat (hord i))
      _ = _ := Finset.sum_coe_sort s _
  rw [← hsum]
  exact hbound.trans_eq (by dsimp [r]; ac_rfl)

/-- For any subset of the representation interval, the zero set is finite
and the sum of its orders satisfies the same bound. This includes the full
interval and closed subintervals, with their endpoints. -/
theorem real_zeroOrder_sum_le_residue_degree_product (K : Set ℝ) (hK : K ⊆ J) :
    {t ∈ K | M t = 0}.Finite ∧
      (∑ᶠ t ∈ {t ∈ K | M t = 0}, analyticOrderNatAt M t) ≤
        2 * S.totalDegree ^ 2 * H.totalDegree * residueDegreeBudget P Q S H := by
  let Z := {t ∈ K | M t = 0}
  let N := 2 * S.totalDegree ^ 2 * H.totalDegree * residueDegreeBudget P Q S H
  have hbound (s : Finset ℝ) (hs : (s : Set ℝ) ⊆ Z) : (∑ t ∈ s, analyticOrderNatAt M t) ≤ N :=
    sum_real_order_le_residue_degree_product hH hJ hJconn hz hu hupos hmark hM hMne s
      (fun t ht => ⟨hK (hs ht).1, (hs ht).2⟩)
  have hpos (t : ℝ) (ht : t ∈ Z) : 1 ≤ analyticOrderNatAt M t := by
    have htJ := hK ht.1
    obtain ⟨_, _, _, hfinite⟩ :=
      exists_pairedLevel_at_energy hH hJ hJconn htJ hz hu hupos hmark hM hMne
    have hnear : ∀ᶠ a in 𝓝 t, a ∈ J := hJ.mem_nhds htJ
    have hM_at : AnalyticAt ℝ M t :=
      ((hu t htJ).fun_mul (analyticAt_realResidueLevel (hz t htJ) (hmark t htJ).2.2)).congr
        (hnear.mono (fun _ hs => (hM hs).symm))
    have hne := hM_at.analyticOrderAt_ne_zero.2 ht.2
    refine Nat.one_le_iff_ne_zero.2 (fun h => hne ?_)
    rw [← Nat.cast_analyticOrderNatAt hfinite, h, Nat.cast_zero]
  have hfinite : Z.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    have hc : s.card ≤ ∑ t ∈ s, analyticOrderNatAt M t := by
      simpa using (Finset.sum_le_sum (s := s) fun t ht => hpos t (hs ht))
    have hcN := hc.trans (hbound s hs)
    rw [hcard] at hcN
    exact Nat.not_succ_le_self N hcN
  refine ⟨hfinite, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfinite]
  exact hbound hfinite.toFinset (by simp)

/-- With the paper's physical degree bounds, the total order is at most
`4D³(D+1)`. No residue nonvanishing condition is imposed. -/
theorem real_zeroOrder_sum_le_four_degree_bound (K : Set ℝ) (hK : K ⊆ J) {D : ℕ}
    (hP : P.totalDegree ≤ D) (hQ : Q.totalDegree ≤ D) (hS : S.totalDegree ≤ D)
    (hHD : H.totalDegree ≤ D + 1) :
    {t ∈ K | M t = 0}.Finite ∧
      (∑ᶠ t ∈ {t ∈ K | M t = 0}, analyticOrderNatAt M t) ≤ 4 * D ^ 3 * (D + 1) := by
  obtain ⟨hfinite, hbound⟩ :=
    real_zeroOrder_sum_le_residue_degree_product hH hJ hJconn hz hu hupos hmark hM hMne K hK
  exact ⟨hfinite, hbound.trans (residue_degree_product_le_four hP hQ hS hHD)⟩

end RealCounting

end SingleResidueQuartic
