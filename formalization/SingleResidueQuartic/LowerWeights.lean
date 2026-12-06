module

public import SingleResidueQuartic.LowerPencil
public import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric weights for the exact pole sequence

The two tail estimates here hold for every length of the sequence. In particular
no finite table of roots, samples, or coefficients is used to control the strip.
-/

open scoped BigOperators
open Finset

@[expose] public section

namespace SingleResidueQuartic.Lower

/-- The same exact rational radius, viewed as a real height. -/
noncomputable def poleHeight (n j : ℕ) : ℝ := radius n j

/-- The paper's real sign multiplier. Indices start at zero. -/
def alternator (j : ℕ) : ℝ := (-1) ^ (j + 1)

theorem alternator_sq (j : ℕ) : alternator j ^ 2 = 1 := by
  rw [alternator, pow_right_comm]
  norm_num

theorem abs_alternator (j : ℕ) : |alternator j| = 1 := by simp [alternator, abs_pow]

theorem alternator_succ (j : ℕ) : alternator (j + 1) = -alternator j := by
  simp [alternator, pow_succ]

@[simp] theorem asymmetry_cast_real (j : ℕ) : (asymmetry j : ℝ) = alternator j / 32 := by
  simp [asymmetry, alternator]

theorem abs_asymmetry_real (j : ℕ) : |(asymmetry j : ℝ)| = 1 / 32 := by
  rw [asymmetry_cast_real, abs_div, abs_alternator, abs_of_nonneg (by norm_num)]

theorem poleHeight_formula (n j : ℕ) : poleHeight n j = (16 : ℝ) ^ (j + 1) / 16 ^ n := by
  simp [poleHeight, radius]

theorem poleHeight_pos (n j : ℕ) : 0 < poleHeight n j := by rw [poleHeight_formula]; positivity

theorem poleHeight_add (n j k : ℕ) :
    poleHeight n (j + k) = poleHeight n j * 16 ^ k := by
  simp only [poleHeight_formula, show j + k + 1 = j + 1 + k by omega, pow_add (16 : ℝ) (j + 1) k]
  ring

theorem poleHeight_succ (n j : ℕ) : poleHeight n (j + 1) = 16 * poleHeight n j := by
  rw [poleHeight_add, pow_one, mul_comm]

theorem poleHeight_strictMono (n : ℕ) : StrictMono (poleHeight n) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [poleHeight_succ]
  linarith [poleHeight_pos n j]

@[simp] theorem poleHeight_last {n : ℕ} (hn : 0 < n) : poleHeight n (n - 1) = 1 := by
  rw [poleHeight_formula, show n - 1 + 1 = n by omega, div_self (by positivity)]

theorem poleHeight_mem {n j : ℕ} (hj : j < n) : poleHeight n j ∈ Set.Icc (poleHeight n 0) 1 := by
  exact ⟨(poleHeight_strictMono n).monotone (Nat.zero_le _),
    ((poleHeight_strictMono n).monotone (show j ≤ n - 1 by omega)).trans_eq
      (poleHeight_last (by omega))⟩

/-- `v = r_j/y` and `v/(1+v²)` from §4. -/
noncomputable def stripWeight (v : ℝ) : ℝ := v / (1 + v ^ 2)

noncomputable def heightWeight (n : ℕ) (y : ℝ) (j : ℕ) : ℝ :=
  stripWeight (poleHeight n j / y)

theorem stripWeight_pos {v : ℝ} (h : 0 < v) : 0 < stripWeight v := by
  unfold stripWeight
  positivity

theorem heightWeight_pos {n j : ℕ} {y : ℝ} (hy : 0 < y) : 0 < heightWeight n y j :=
  stripWeight_pos (div_pos (poleHeight_pos _ _) hy)

private theorem stripWeight_le {v : ℝ} (h : 0 ≤ v) : stripWeight v ≤ v := by
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [mul_nonneg h (sq_nonneg v)]

private theorem stripWeight_ge_half {v : ℝ} (h : 0 ≤ v) (h' : v ≤ 1) :
    v / 2 ≤ stripWeight v := by
  apply (le_div_iff₀ (by positivity)).2
  have hv2 : v ^ 2 ≤ 1 := by nlinarith [mul_nonneg h (sub_nonneg.mpr h')]
  nlinarith [mul_nonneg h (sub_nonneg.mpr hv2)]

private theorem weight_flip {v : ℝ} (h : v ≠ 0) : stripWeight v⁻¹ = stripWeight v := by
  unfold stripWeight
  field_simp
  ring

private theorem left_weight_bound {n j i : ℕ} {y : ℝ} (hy : 0 < y) (hi : i < j) :
    heightWeight n y (j - 1 - i) ≤ (poleHeight n j / y) * (1 / 16 : ℝ) ^ (i + 1) := by
  have he : j - 1 - i + (i + 1) = j := by omega
  have hr := poleHeight_add n (j - 1 - i) (i + 1)
  rw [he] at hr
  have hp : (16 : ℝ) ^ (i + 1) * (1 / 16 : ℝ) ^ (i + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ ≤ poleHeight n (j - 1 - i) / y := stripWeight_le (by positivity [poleHeight_pos n (j - 1 - i)])
    _ = _ := by rw [hr, mul_div_right_comm, mul_assoc, hp, mul_one]

private theorem right_weight_bound {n j : ℕ} {y : ℝ} (hy : 0 < y) (i : ℕ) :
    heightWeight n y (j + 1 + i) ≤ (y / poleHeight n j) * (1 / 16 : ℝ) ^ (i + 1) := by
  have hj := poleHeight_pos n j
  have hj' := poleHeight_pos n (j + 1 + i)
  unfold heightWeight
  rw [← weight_flip (div_ne_zero hj'.ne' hy.ne'), inv_div]
  calc
    _ ≤ y / poleHeight n (j + 1 + i) := stripWeight_le (by positivity)
    _ = _ := by
      rw [show j + 1 + i = j + (i + 1) by omega, poleHeight_add, div_pow, one_pow, ← div_div, div_eq_mul_one_div]

private theorem geom_tail_le {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (k : ℕ) :
    (∑ i ∈ range k, q ^ (i + 1)) ≤ q / (1 - q) := by
  simp only [pow_succ, ← sum_mul]
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_right _ hq.le
  rw [geom_sum_eq (ne_of_lt h₁), ← one_div, show q - 1 = -(1 - q) by ring, div_neg, ← neg_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq.le k]) (by linarith)

private theorem sum_with_center (f : ℕ → ℝ) {n j : ℕ} (hj : j < n) :
    ∑ i ∈ range n, f i =
      (∑ i ∈ range j, f (j - 1 - i)) + f j + ∑ i ∈ range (n - (j + 1)), f (j + 1 + i) := by
  conv_lhs => rw [show n = j + 1 + (n - (j + 1)) by omega, sum_range_add, sum_range_succ]
  rw [sum_range_reflect f j]

private theorem sum_with_adjacent (f : ℕ → ℝ) {n j : ℕ} (hj : j + 1 < n) :
    ∑ i ∈ range n, f i =
      (∑ i ∈ range j, f (j - 1 - i)) + f j + f (j + 1) +
        ∑ i ∈ range (n - (j + 2)), f (j + 2 + i) := by
  conv_lhs => rw [show n = j + 2 + (n - (j + 2)) by omega, sum_range_add,
    show j + 2 = (j + 1) + 1 by omega, sum_range_succ, sum_range_succ]
  rw [sum_range_reflect f j]

private theorem sum_le_scale_tail (f : ℕ → ℝ) {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q)
    (h₁ : q < 1) (k : ℕ) (h : ∀ i < k, f i ≤ a * q ^ (i + 1)) :
    (∑ i ∈ range k, f i) ≤ a * (q / (1 - q)) := by
  calc
    _ ≤ ∑ i ∈ range k, a * q ^ (i + 1) := sum_le_sum (fun i hi => h i (mem_range.mp hi))
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (geom_tail_le hq h₁ k) ha

private theorem two_weights_ge {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hσ₁ : σ ≤ 1)
    (hδ₁ : δ ≤ 1) (hprod : σ * δ = 1 / 16) :
    8 / 17 ≤ stripWeight σ + stripWeight δ := by
  have hlo : (1 / 2 : ℝ) ≤ σ + δ := by
    by_contra! h
    nlinarith [sq_nonneg (σ - δ), mul_pos (sub_pos.mpr h) (show 0 < σ + δ + 1 / 2 by positivity)]
  have hhi : σ + δ ≤ 17 / 16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hσ₁) (sub_nonneg.mpr hδ₁)]
  have hformula : stripWeight σ + stripWeight δ =
      (σ + δ) * (1 + σ * δ) / ((1 - σ * δ)^2 + (σ + δ)^2) := by
    unfold stripWeight
    have hne : (1 - σ * δ)^2 + (σ + δ)^2 ≠ 0 := by
      rw [hprod]
      positivity
    field_simp
    ring
  rw [hformula, hprod]
  apply (le_div_iff₀ (by positivity : 0 < (1 - (1 / 16 : ℝ))^2 + (σ + δ)^2)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ 225 / 128 - (σ + δ) by linarith)]

private theorem adjacent_cover {n : ℕ} (hn : 2 ≤ n) {y : ℝ}
    (hy : y ∈ Set.Icc (poleHeight n 0) 1) :
    ∃ j, j + 1 < n ∧ poleHeight n j ≤ y ∧ y ≤ poleHeight n (j + 1) := by
  have last := poleHeight_last (n := n) (by omega)
  have existsIndex : ∃ k, y ≤ poleHeight n (k + 1) := by
    refine ⟨n - 2, ?_⟩
    simpa only [show n - 2 + 1 = n - 1 by omega, last] using hy.2
  refine ⟨Nat.find existsIndex, ?_, ?_, Nat.find_spec existsIndex⟩
  · have h := Nat.find_min' existsIndex (m := n - 2) (by
      simpa only [show n - 2 + 1 = n - 1 by omega, last] using hy.2)
    omega
  · cases h : Nat.find existsIndex with
    | zero => exact hy.1
    | succ k => exact (lt_of_not_ge (Nat.find_min existsIndex (show k < Nat.find existsIndex by omega))).le

/-- Uniform adjacent-pair bound of the frozen strip. -/
theorem sum_weights_lt_five_squares {n : ℕ} (hn : 2 ≤ n) {y : ℝ}
    (hy : y ∈ Set.Icc (poleHeight n 0) 1) :
    (∑ k ∈ range n, heightWeight n y k) < 5 * ∑ k ∈ range n, heightWeight n y k ^ 2 := by
  obtain ⟨j, hj, hjl, hjr⟩ := adjacent_cover hn hy
  have hy' := (poleHeight_pos n 0).trans_le hy.1
  let σ := poleHeight n j / y
  let δ := y / poleHeight n (j + 1)
  let W := heightWeight n y j + heightWeight n y (j + 1)
  have hσ : 0 < σ := div_pos (poleHeight_pos _ _) hy'
  have hδ : 0 < δ := div_pos hy' (poleHeight_pos _ _)
  have hσ₁ : σ ≤ 1 := (div_le_one hy').2 hjl
  have hδ₁ : δ ≤ 1 := (div_le_one (poleHeight_pos _ _)).2 hjr
  have hprod : σ * δ = 1 / 16 := by
    dsimp [σ, δ]
    rw [poleHeight_succ]
    have hp := (poleHeight_pos n j).ne'
    field_simp
  have hW : W = stripWeight σ + stripWeight δ := by
    dsimp [W, heightWeight, σ, δ]
    rw [← weight_flip (div_ne_zero (poleHeight_pos n (j + 1)).ne' hy'.ne'), inv_div]
  have hWlo : 8 / 17 ≤ W := hW ▸ two_weights_ge hσ hδ hσ₁ hδ₁ hprod
  have hWpos : 0 < W := by linarith
  have hWsum : σ + δ ≤ 2 * W := by
    rw [hW]
    linarith [stripWeight_ge_half hσ.le hσ₁, stripWeight_ge_half hδ.le hδ₁]
  have hleft : (∑ i ∈ range j, heightWeight n y (j - 1 - i)) ≤ σ / 15 := by
    have h := sum_le_scale_tail _ hσ.le (by norm_num : (0:ℝ) < 1 / 16) (by norm_num) j
      (fun i hi => left_weight_bound hy' hi)
    norm_num at h
    linarith
  have hright : (∑ i ∈ range (n - (j + 2)), heightWeight n y (j + 2 + i)) ≤ δ / 15 := by
    have h := sum_le_scale_tail _ hδ.le (by norm_num : (0:ℝ) < 1 / 16) (by norm_num) (n - (j + 2))
      (fun i _ => right_weight_bound (j := j + 1) hy' i)
    norm_num at h
    linarith
  have hsq : W ^ 2 / 2 ≤ (∑ k ∈ range n, heightWeight n y k ^ 2) := by
    rw [sum_with_adjacent _ hj]
    have hleft' : 0 ≤ ∑ i ∈ range j, heightWeight n y (j - 1 - i) ^ 2 := by positivity
    have hright' : 0 ≤ ∑ i ∈ range (n - (j + 2)), heightWeight n y (j + 2 + i) ^ 2 := by positivity
    dsimp [W]
    nlinarith [sq_nonneg (heightWeight n y j - heightWeight n y (j + 1))]
  calc
    _ ≤ 17 * W / 15 := by
      rw [sum_with_adjacent _ hj]
      dsimp [W] at hWsum ⊢
      linarith
    _ < 5 * (W ^ 2 / 2) := by
      nlinarith [mul_pos hWpos (show 0 < 5 * W / 2 - 17 / 15 by linarith)]
    _ ≤ _ := by linarith

@[simp] theorem weight_at_center (n j : ℕ) : heightWeight n (poleHeight n j) j = 1 / 2 := by
  norm_num [heightWeight, stripWeight, div_self (poleHeight_pos n j).ne']

/-- The off-center weight sums needed for the sign at `y = r_j`. -/
theorem sample_tail_bounds (n j : ℕ) :
    let y := poleHeight n j
    (∑ i ∈ range j, heightWeight n y (j - 1 - i)) ≤ 1 / 15 ∧
      (∑ i ∈ range (n - (j + 1)), heightWeight n y (j + 1 + i)) ≤ 1 / 15 ∧
      (∑ i ∈ range j, heightWeight n y (j - 1 - i) ^ 2) ≤ 1 / 255 ∧
      (∑ i ∈ range (n - (j + 1)), heightWeight n y (j + 1 + i) ^ 2) ≤ 1 / 255 := by
  dsimp only
  let y := poleHeight n j
  have hy : 0 < y := poleHeight_pos _ _
  have hl : ∀ i < j, heightWeight n y (j - 1 - i) ≤ (1 / 16 : ℝ) ^ (i + 1) := by
    intro i hi
    simpa only [show poleHeight n j / y = 1 from div_self hy.ne', one_mul] using left_weight_bound (n := n) hy hi
  have hr (i : ℕ) : heightWeight n y (j + 1 + i) ≤ (1 / 16 : ℝ) ^ (i + 1) := by
    simpa only [show y / poleHeight n j = 1 from div_self hy.ne', one_mul] using right_weight_bound (n := n) (j := j) hy i
  have sqBound {a : ℝ} {i : ℕ} (ha : 0 ≤ a) (h : a ≤ (1 / 16 : ℝ) ^ (i + 1)) :
      a ^ 2 ≤ (1 / 256 : ℝ) ^ (i + 1) := by
    calc
      a ^ 2 ≤ ((1 / 16 : ℝ) ^ (i + 1)) ^ 2 := pow_le_pow_left₀ ha h _
      _ = _ := by rw [pow_right_comm]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := sum_le_scale_tail _ zero_le_one (by norm_num : (0:ℝ) < 1 / 16) (by norm_num) j
      (fun i hi => by simpa using hl i hi)
    norm_num at h
    exact h
  · have h := sum_le_scale_tail _ zero_le_one (by norm_num : (0:ℝ) < 1 / 16) (by norm_num) (n - (j + 1))
      (fun i _ => by simpa using hr i)
    norm_num at h
    exact h
  · have h := sum_le_scale_tail _ zero_le_one (by norm_num : (0:ℝ) < 1 / 256) (by norm_num) j
      (fun i hi => by simpa using sqBound (heightWeight_pos hy).le (hl i hi))
    norm_num at h
    exact h
  · have h := sum_le_scale_tail _ zero_le_one (by norm_num : (0:ℝ) < 1 / 256) (by norm_num) (n - (j + 1))
      (fun i _ => by simpa using sqBound (heightWeight_pos hy).le (hr i))
    norm_num at h
    exact h

/-- Sum splitting is shared by the geometric bounds and by the alternating signal estimate. -/
theorem sum_range_at_sample (f : ℕ → ℝ) {n j : ℕ} (hj : j < n) :
    ∑ i ∈ range n, f i =
      (∑ i ∈ range j, f (j - 1 - i)) + f j + ∑ i ∈ range (n - (j + 1)), f (j + 1 + i) :=
  sum_with_center f hj

theorem sample_square_sum_le {n j : ℕ} (hj : j < n) :
    (∑ i ∈ range n, heightWeight n (poleHeight n j) i ^ 2) ≤ 1 / 4 + 2 / 255 := by
  obtain ⟨_, _, hl, hr⟩ := sample_tail_bounds n j
  rw [sum_with_center _ hj, weight_at_center]
  nlinarith

end SingleResidueQuartic.Lower
