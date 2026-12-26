module

public import SingleResidueQuartic.LowerWeights
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saturating the degree of the actual level polynomial in §4

Use the signs of the pole-cleared polynomial **at** each adjacent pair of poles,
so no limit argument for the partial fractions is needed at a real pole.
-/

@[expose] public noncomputable section

open Finset Polynomial
open scoped BigOperators Polynomial

namespace SingleResidueQuartic.Lower

/-- `D_g(g-s)` with coefficients evaluated in the indicated field. -/
def levelPolynomial {K : Type*} [Field K] [CharZero K] (n : ℕ) (s : K) : K[X] :=
  (numerator n).map (Rat.castHom K) - C s * (denominator n).map (Rat.castHom K)

/-- The pole factor that remains at either signed point of a particular radius. -/
def poleProduct (n j : ℕ) : ℝ :=
  ∏ k ∈ (range n).erase j, (poleHeight n j ^ 2 - poleHeight n k ^ 2)

private theorem eval_pair_real (n j : ℕ) (x : ℝ) :
    ((pairFactor n j).map (Rat.castHom ℝ)).eval x = x^2 - poleHeight n j ^ 2 := by
  simp [pairFactor, poleHeight]

private theorem eval_level_at_pole {n j : ℕ} (hj : j < n) (s x : ℝ)
    (hx : x^2 = poleHeight n j^2) :
    (levelPolynomial n s).eval x =
      2 * poleHeight n j * (poleHeight n j + (asymmetry j : ℝ) * x) * poleProduct n j := by
  classical
  have hmem : j ∈ range n := mem_range.mpr hj
  have hzero (k : ℕ) (sk : Finset ℕ) (h : j ∈ sk) :
      (∏ i ∈ sk, ((pairFactor n i).map (Rat.castHom ℝ)).eval x) = 0 := by
    rw [← mul_prod_erase _ _ h, eval_pair_real, hx, sub_self, zero_mul]
  simp only [levelPolynomial, denominator, numerator, Polynomial.map_prod, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_add, eval_sub, eval_mul, eval_prod, eval_finsetSum,
    eval_add, map_C, map_X, eval_C, eval_X, Rat.coe_castHom, Rat.cast_mul, Rat.cast_ofNat]
  rw [hzero j _ hmem, mul_zero, sub_zero, sum_eq_single_of_mem j hmem]
  · simp only [poleHeight, poleProduct, eval_pair_real, hx]
  · intro k hk hkj
    rw [hzero k _ (mem_erase.mpr ⟨Ne.symm hkj, hmem⟩), mul_zero]

private theorem poleSquare_strictMono (n : ℕ) : StrictMono (fun j => poleHeight n j ^ 2) := by
  intro a b hab
  exact pow_lt_pow_left₀ ((poleHeight_strictMono n) hab) (poleHeight_pos n a).le (by decide)

private theorem adjacent_pole_products {n j : ℕ} (hj : j + 1 < n) :
    poleProduct n j * poleProduct n (j + 1) < 0 := by
  classical
  let E := ((range n).erase j).erase (j + 1)
  have h₁ : j + 1 ∈ (range n).erase j := mem_erase.mpr ⟨by omega, mem_range.mpr hj⟩
  have h₂ : j ∈ (range n).erase (j + 1) := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  have hmono := poleSquare_strictMono n
  have hdiff : poleHeight n j^2 < poleHeight n (j + 1)^2 := hmono (by omega)
  have hpos : 0 < ∏ k ∈ E,
      (poleHeight n j^2 - poleHeight n k^2) * (poleHeight n (j + 1)^2 - poleHeight n k^2) := by
    apply prod_pos
    intro k hk
    have hkj₁ : k ≠ j + 1 := (mem_erase.mp hk).1
    have hkj : k ≠ j := (mem_erase.mp (mem_erase.mp hk).2).1
    by_cases hh : k < j
    · exact mul_pos (sub_pos.mpr (hmono hh)) (sub_pos.mpr (hmono (by omega)))
    · have hh' : j + 1 < k := by omega
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (hmono (by omega))) (sub_neg.mpr (hmono hh'))
  unfold poleProduct
  have hE : ((range n).erase (j + 1)).erase j = E := by
    ext k
    simp only [E, mem_erase, and_left_comm]
  rw [← mul_prod_erase _ _ h₁, ← mul_prod_erase _ _ h₂, hE]
  change ((poleHeight n j^2 - poleHeight n (j + 1)^2) * ∏ k ∈ E, (poleHeight n j^2 - poleHeight n k^2)) *
    ((poleHeight n (j + 1)^2 - poleHeight n j^2) * ∏ k ∈ E, (poleHeight n (j + 1)^2 - poleHeight n k^2)) < 0
  rw [mul_mul_mul_comm, ← prod_mul_distrib]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hdiff) (sub_pos.mpr hdiff)) hpos

private theorem pole_prefactor_pos (n j : ℕ) (σ : ℝ) (hσ : |σ| = 1) :
    0 < 2 * poleHeight n j * (poleHeight n j + (asymmetry j : ℝ) * (σ * poleHeight n j)) := by
  have hr := poleHeight_pos n j
  have hα : |(asymmetry j : ℝ) * σ| = 1 / 32 := by
    rw [abs_mul, abs_asymmetry_real, hσ, mul_one]
  have hp : 0 < 1 + (asymmetry j : ℝ) * σ := by linarith [(abs_le.mp hα.le).1]
  rw [← mul_assoc (asymmetry j : ℝ), ← one_add_mul]
  positivity

private theorem opposite_level_signs {n j : ℕ} (hj : j + 1 < n) (s σ : ℝ) (hσ : |σ| = 1) :
    (levelPolynomial n s).eval (σ * poleHeight n j) *
      (levelPolynomial n s).eval (σ * poleHeight n (j + 1)) < 0 := by
  have hs : σ^2 = 1 := by rw [← sq_abs, hσ, one_pow]
  rw [eval_level_at_pole (by omega : j < n) s _ (by rw [mul_pow, hs, one_mul]),
    eval_level_at_pole hj s _ (by rw [mul_pow, hs, one_mul]), mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_pos (pole_prefactor_pos n j σ hσ) (pole_prefactor_pos n (j + 1) σ hσ))
    (adjacent_pole_products hj)

private theorem root_between_opposite {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (h : p.eval a * p.eval b < 0) : ∃ x ∈ Set.Ioo a b, p.eval x = 0 := by
  have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc a b) := fun x _ =>
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p x (Set.mem_univ x)).continuousAt.continuousWithinAt
  rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact intermediate_value_Ioo' hab.le hcont ⟨hb, ha⟩
  · exact intermediate_value_Ioo hab.le hcont ⟨ha, hb⟩

/-- A distinct real root in every positive gap, for *every* real level `s`. -/
theorem exists_positive_gap_root {n j : ℕ} (hj : j + 1 < n) (s : ℝ) :
    ∃ x ∈ Set.Ioo (poleHeight n j) (poleHeight n (j + 1)), (levelPolynomial n s).eval x = 0 := by
  have hp := opposite_level_signs hj s 1 (abs_one)
  simp only [one_mul] at hp
  exact root_between_opposite ((poleHeight_strictMono n) (by omega)) hp

/-- The reflected gaps, not reflected solutions: the pencil need not be even. -/
theorem exists_negative_gap_root {n j : ℕ} (hj : j + 1 < n) (s : ℝ) :
    ∃ x ∈ Set.Ioo (-poleHeight n (j + 1)) (-poleHeight n j), (levelPolynomial n s).eval x = 0 := by
  have hp := opposite_level_signs hj s (-1) (by norm_num)
  simp only [neg_one_mul] at hp
  exact root_between_opposite (neg_lt_neg ((poleHeight_strictMono n) (by omega))) (by rwa [mul_comm])

private theorem levelPolynomial_complex (n : ℕ) (s : ℝ) :
    levelPolynomial n (s : ℂ) = (levelPolynomial n s).map Complex.ofRealHom := by
  simp only [levelPolynomial, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_map]
  rfl

private theorem eval_levelPolynomial_ofReal {n : ℕ} {s x : ℝ}
    (hx : (levelPolynomial n s).eval x = 0) : (levelPolynomial n (s : ℂ)).eval (x : ℂ) = 0 := by
  rw [levelPolynomial_complex, show (x : ℂ) = Complex.ofRealHom x from rfl, eval_map_apply, hx, map_zero]

theorem eval_levelPolynomial {n : ℕ} {s z : ℂ} (hz : z.im ≠ 0) :
    (levelPolynomial n s).eval z = ((denominator n).map (Rat.castHom ℂ)).eval z * (inverseFunction n z - s) := by
  simp only [levelPolynomial, eval_sub, eval_mul, eval_C, eval_numerator hz]
  ring

private theorem level_natDegree_le (n : ℕ) (s : ℂ) : (levelPolynomial n s).natDegree ≤ 2 * n := by
  unfold levelPolynomial
  exact (natDegree_sub_le _ _).trans (max_le
    (natDegree_map_le.trans ((numerator_natDegree_le n).trans (Nat.sub_le ..)))
    ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans_eq (denominator_natDegree n))))

private theorem level_nonzero {n : ℕ} (hn : 2 ≤ n) (s : ℝ) : levelPolynomial n (s : ℂ) ≠ 0 := by
  have h := opposite_level_signs (j := 0) (by omega : 0 + 1 < n) s 1 abs_one
  intro hzero
  rw [levelPolynomial_complex, Polynomial.map_eq_zero_iff Complex.ofReal_injective] at hzero
  simp [hzero] at h

private theorem level_conj_zero {n : ℕ} {s : ℝ} {a : ℂ} (ha : (levelPolynomial n (s : ℂ)).eval a = 0) :
    (levelPolynomial n (s : ℂ)).eval (star a) = 0 := by
  rw [levelPolynomial_complex] at ha ⊢
  have hcomm : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by ext x; simp
  rw [← hcomm, ← Polynomial.map_map, ← starRingEnd_apply, eval_map_apply, ha, map_zero]

/-- Saturation by the real gaps and the conjugate pair. An upper-half-plane root
forces a nonzero level, is simple, and is the only upper-half-plane root. -/
theorem level_root_saturation {n : ℕ} (hn : 2 ≤ n) {s : ℝ} {a : ℂ} (ha : 0 < a.im)
    (har : (levelPolynomial n (s : ℂ)).eval a = 0) :
    s ≠ 0 ∧ (levelPolynomial n (s : ℂ)).derivative.eval a ≠ 0 ∧
      ∀ z : ℂ, 0 < z.im → (levelPolynomial n (s : ℂ)).eval z = 0 → z = a := by
  classical
  let p := levelPolynomial n (s : ℂ)
  have hp : p ≠ 0 := level_nonzero hn s
  choose f hf hf0 using fun i : Fin (n - 1) =>
    exists_positive_gap_root (n := n) (j := (i : ℕ)) (by omega) s
  choose g hg hg0 using fun i : Fin (n - 1) =>
    exists_negative_gap_root (n := n) (j := (i : ℕ)) (by omega) s
  have hinjf : Function.Injective f := by
    have hm : StrictMono f := by
      intro i j hij
      exact (hf i).2.trans_le (((poleHeight_strictMono n).monotone (show (i : ℕ) + 1 ≤ j by omega)).trans
        (hf j).1.le)
    exact hm.injective
  have hinjg : Function.Injective g := by
    have hm : StrictAnti g := by
      intro i j hij
      have hr := (poleHeight_strictMono n).monotone (show (i : ℕ) + 1 ≤ j by omega)
      exact (hg j).2.trans_le ((neg_le_neg hr).trans (hg i).1.le)
    exact hm.injective
  let F := univ.image (fun i => (f i : ℂ))
  let G := univ.image (fun i => (g i : ℂ))
  have hF : ∀ z ∈ F, 0 < z.re ∧ z.im = 0 ∧ p.eval z = 0 := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact ⟨by simpa using (poleHeight_pos n (i : ℕ)).trans (hf i).1, by simp,
      eval_levelPolynomial_ofReal (hf0 i)⟩
  have hG : ∀ z ∈ G, z.re < 0 ∧ z.im = 0 ∧ p.eval z = 0 := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact ⟨by simpa using (hg i).2.trans (neg_neg_of_pos (poleHeight_pos n (i : ℕ))), by simp,
      eval_levelPolynomial_ofReal (hg0 i)⟩
  have hdisj : Disjoint F G := disjoint_left.mpr fun z hf' hg' =>
    lt_asymm (hF z hf').1 (hG z hg').1
  have hReal (z : ℂ) (hz : z ∈ F ∪ G) : z.im = 0 ∧ p.eval z = 0 := by
    rcases mem_union.mp hz with hz | hz
    · exact (hF z hz).2
    · exact (hG z hz).2
  have hc : (star a).im < 0 := by simpa using neg_neg_of_pos ha
  have hcroot : p.eval (star a) = 0 := level_conj_zero har
  let all := insert a (insert (star a) (F ∪ G))
  have hcard : all.card = 2 * n := by
    have ha₁ : a ∉ insert (star a) (F ∪ G) := by
      simp only [mem_insert, not_or]
      exact ⟨fun h => (lt_asymm ha (h ▸ hc)), fun h => ha.ne' (hReal _ h).1⟩
    have ha₂ : star a ∉ F ∪ G := fun h => hc.ne (hReal _ h).1
    have hcf : F.card = n - 1 := by
      dsimp [F]
      have hi : Function.Injective (fun i => (f i : ℂ)) := fun _ _ h => hinjf (Complex.ofReal_injective h)
      rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
    have hcg : G.card = n - 1 := by
      dsimp [G]
      have hi : Function.Injective (fun i => (g i : ℂ)) := fun _ _ h => hinjg (Complex.ofReal_injective h)
      rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
    rw [show all = _ from rfl, card_insert_of_notMem ha₁, card_insert_of_notMem ha₂,
      card_union_of_disjoint hdisj, hcf, hcg]
    omega
  have hsub : all ⊆ p.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    rcases mem_insert.mp hz with he | hz
    · exact he ▸ har
    rcases mem_insert.mp hz with he | hz
    · exact he ▸ hcroot
    exact (hReal z hz).2
  have hbnd := (card_le_card hsub).trans (Multiset.toFinset_card_le p.roots)
  have hdeg := card_roots' p
  have hnodup : p.roots.Nodup := by
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    exact le_antisymm (Multiset.toFinset_card_le p.roots) (hdeg.trans ((level_natDegree_le n _).trans
      (hcard.symm.trans_le (card_le_card hsub))))
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have h' : p.natDegree ≤ 2 * n - 1 := by
      simp only [p, he, Complex.ofReal_zero, levelPolynomial, map_zero, zero_mul, sub_zero]
      exact natDegree_map_le.trans (numerator_natDegree_le n)
    exact (by omega : False)
  · intro he
    have hlt := (one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨har, he⟩
    rw [← count_roots] at hlt
    exact (not_lt_of_ge (Multiset.nodup_iff_count_le_one.mp hnodup a)) hlt
  · intro z hzi hz
    have eq : all = p.roots.toFinset := by
      apply eq_of_subset_of_card_le hsub
      exact (Multiset.toFinset_card_le p.roots).trans (hdeg.trans ((level_natDegree_le n _).trans_eq hcard.symm))
    have hza : z ∈ all := by rw [eq, Multiset.mem_toFinset, mem_roots hp]; exact hz
    rcases mem_insert.mp hza with h | h
    · exact h
    rcases mem_insert.mp h with h' | h'
    · exact (lt_asymm hzi (h' ▸ hc)).elim
    · exact (hzi.ne' (hReal _ h').1).elim

/-- From a marked point where `g(w)=s` is real, obtain its true affine pencil
parameter `t = -1/s` and a simple root of that pencil. -/
theorem inverse_level_pencil {n : ℕ} (hn : 2 ≤ n) {a : ℂ} (ha : 0 < a.im)
    (hreal : (inverseFunction n a).im = 0) :
    let s := (inverseFunction n a).re
    let t := -s⁻¹
    s ≠ 0 ∧ (pencil n (t : ℂ)).eval a = 0 ∧ (pencil n (t : ℂ)).derivative.eval a ≠ 0 ∧
      ∀ z : ℂ, 0 < z.im → (pencil n (t : ℂ)).eval z = 0 → z = a := by
  dsimp only
  let s := (inverseFunction n a).re
  change s ≠ 0 ∧ _
  have he : inverseFunction n a = (s : ℂ) := Complex.ext rfl (by simpa using hreal)
  have har : (levelPolynomial n (s : ℂ)).eval a = 0 := by
    rw [eval_levelPolynomial ha.ne', he, sub_self, mul_zero]
  obtain ⟨hs, hsimple, hunique⟩ := level_root_saturation hn ha har
  have hcs : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hp : pencil n (((-s⁻¹ : ℝ)) : ℂ) = C (s : ℂ)⁻¹ * levelPolynomial n (s : ℂ) := by
    simp only [pencil, levelPolynomial, Complex.ofReal_neg, Complex.ofReal_inv, map_neg, neg_mul,
      sub_neg_eq_add, mul_sub, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hcs, C_1, one_mul]
    abel
  refine ⟨hs, ?_, ?_, ?_⟩
  · rw [hp, eval_mul, har, mul_zero]
  · rw [hp, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
    exact mul_ne_zero (inv_ne_zero hcs) hsimple
  · intro z hz hzr
    rw [hp, eval_mul, eval_C] at hzr
    exact hunique z hz ((mul_eq_zero.mp hzr).resolve_left (inv_ne_zero hcs))

end SingleResidueQuartic.Lower
