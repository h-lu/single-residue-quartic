module

public import SingleResidueQuartic.LowerWeights
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The strict strip and the alternating offsets of §4

The normalized denominator of each pair is `1 + stripError v u`, where
`v = r_j / y` and `w = y (u + i)`.  The uniform derivative comparison uses the
adjacent-pair bound, and the strict signs at the samples use the two geometric tails.
-/

@[expose] public noncomputable section

open Finset Set
open scoped BigOperators

namespace SingleResidueQuartic.Lower

def stripBase (v : ℝ) : ℝ := 1 + v ^ 2

def stripQuadratic (v : ℝ) : ℝ := 2 * (1 - v ^ 2) / stripBase v ^ 2

def stripQuartic (v : ℝ) : ℝ := (stripBase v ^ 2)⁻¹

/-- The normalized denominator error in §4. -/
def stripError (v u : ℝ) : ℝ := stripQuadratic v * u ^ 2 + stripQuartic v * u ^ 4

private def errorSlope (v u : ℝ) : ℝ := stripQuadratic v * (2 * u) + stripQuartic v * (4 * u ^ 3)

def stripOddFactor (v u : ℝ) : ℝ := u / (1 + stripError v u)

def stripEvenFactor (v u : ℝ) : ℝ := (1 + u ^ 2 / stripBase v) / (1 + stripError v u)

private def oddSlope (v u : ℝ) : ℝ :=
  (1 + stripError v u - u * errorSlope v u) / (1 + stripError v u) ^ 2

private def evenSlope (v u : ℝ) : ℝ :=
  (2 * u / stripBase v * (1 + stripError v u) - (1 + u ^ 2 / stripBase v) * errorSlope v u) /
    (1 + stripError v u) ^ 2

def stripSummand (α v u : ℝ) : ℝ :=
  2 * stripWeight v ^ 2 * stripOddFactor v u + α * stripWeight v * stripEvenFactor v u

/-- `F(u,y) = -Im(g(y(u+i)))/2`, in the normalized coordinates of §4. -/
def stripEquation (n : ℕ) (u y : ℝ) : ℝ :=
  ∑ j ∈ range n, stripSummand (asymmetry j : ℝ) (poleHeight n j / y) u

/-- The closed strip on which all derivative bounds hold. -/
def strip : Set ℝ := Icc (-(1 / 8 : ℝ)) (1 / 8)

private theorem one_le_base (v : ℝ) : 1 ≤ stripBase v := by unfold stripBase; exact le_add_of_nonneg_right (sq_nonneg _)

private theorem base_pos (v : ℝ) : 0 < stripBase v := zero_lt_one.trans_le (one_le_base v)

private theorem quad_bound (v : ℝ) : |stripQuadratic v| ≤ 2 := by
  have hb := base_pos v
  have h₁ := one_le_base v
  have hdiff : |1 - v ^ 2| ≤ stripBase v := by
    unfold stripBase
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hb2 := pow_pos hb 2
  unfold stripQuadratic
  rw [abs_div, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num), abs_of_pos hb2]
  exact (div_le_iff₀ hb2).2 (by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr h₁)])

private theorem quart_bound (v : ℝ) : |stripQuartic v| ≤ 1 := by
  have hb := base_pos v
  have h₁ : 1 ≤ stripBase v ^ 2 := by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr (one_le_base v))]
  rw [stripQuartic, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ h₁

private theorem error_bounds {u : ℝ} (hu : u ∈ strip) (v : ℝ) :
    |stripError v u| < 1 / 16 ∧ |errorSlope v u| < 9 / 16 := by
  have hau : |u| ≤ 1 / 8 := abs_le.mpr hu
  have hp (k : ℕ) : |u| ^ k ≤ (1 / 8 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg _) hau k
  constructor
  · unfold stripError
    calc
      _ ≤ |stripQuadratic v * u ^ 2| + |stripQuartic v * u ^ 4| := abs_add_le _ _
      _ ≤ 2 * (1 / 8 : ℝ)^2 + 1 * (1 / 8 : ℝ)^4 := by
        simp only [abs_mul, abs_pow]
        exact add_le_add (mul_le_mul (quad_bound _) (hp 2) (by positivity) (by norm_num))
          (mul_le_mul (quart_bound _) (hp 4) (by positivity) zero_le_one)
      _ < 1 / 16 := by norm_num
  · unfold errorSlope
    calc
      _ ≤ |stripQuadratic v * (2 * u)| + |stripQuartic v * (4 * u ^ 3)| := abs_add_le _ _
      _ ≤ 2 * (2 * (1 / 8 : ℝ)) + 1 * (4 * (1 / 8 : ℝ)^3) := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
          abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4), abs_pow]
        exact add_le_add (mul_le_mul (quad_bound _) (by linarith) (by positivity) (by norm_num))
          (mul_le_mul (quart_bound _) (by linarith [hp 3]) (by positivity) zero_le_one)
      _ < 9 / 16 := by norm_num

private theorem normalized_bounds {u : ℝ} (hu : u ∈ strip) (v : ℝ) :
    15 / 16 < 1 + stripError v u ∧ 1 + stripError v u < 17 / 16 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (error_bounds hu v).1
  exact ⟨by linarith, by linarith⟩

private theorem hasDerivAt_error (v u : ℝ) :
    HasDerivAt (stripError v) (errorSlope v u) u := by
  unfold stripError errorSlope
  convert (((hasDerivAt_id u).pow 2).const_mul (stripQuadratic v)).add
    (((hasDerivAt_id u).pow 4).const_mul (stripQuartic v)) using 1
  · rfl
  · simp

private theorem hasDerivAt_oddFactor {u : ℝ} (hu : u ∈ strip) (v : ℝ) :
    HasDerivAt (stripOddFactor v) (oddSlope v u) u := by
  unfold stripOddFactor oddSlope
  simpa only [id_eq, one_mul] using (hasDerivAt_id u).fun_div ((hasDerivAt_error v u).const_add 1)
    ((show (0 : ℝ) < 15 / 16 by norm_num).trans (normalized_bounds hu v).1).ne'

private theorem hasDerivAt_evenFactor {u : ℝ} (hu : u ∈ strip) (v : ℝ) :
    HasDerivAt (stripEvenFactor v) (evenSlope v u) u := by
  unfold stripEvenFactor evenSlope
  convert ((((hasDerivAt_id u).pow 2).div_const (stripBase v)).const_add 1).fun_div
    ((hasDerivAt_error v u).const_add 1)
    ((show (0 : ℝ) < 15 / 16 by norm_num).trans (normalized_bounds hu v).1).ne' using 1
  · rfl
  · simp

private theorem factor_slope_bounds {u : ℝ} (hu : u ∈ strip) (v : ℝ) :
    (3 / 4 < oddSlope v u ∧ oddSlope v u < 3 / 2) ∧ |evenSlope v u| < 1 := by
  let H := 1 + stripError v u
  let E := errorSlope v u
  have hH := normalized_bounds hu v
  change 15 / 16 < H ∧ H < 17 / 16 at hH
  have hH0 : 0 < H := by linarith [hH.1]
  have hE : |E| ≤ 9 / 16 := (error_bounds hu v).2.le
  have hu' : |u| ≤ 1 / 8 := abs_le.mpr hu
  have huE : |u * E| ≤ 9 / 128 := by
    rw [abs_mul]
    exact (mul_le_mul hu' hE (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hsq_lo : (15 / 16 : ℝ)^2 ≤ H^2 := pow_le_pow_left₀ (by norm_num) hH.1.le _
  have hsq_hi : H^2 ≤ (17 / 16 : ℝ)^2 := pow_le_pow_left₀ hH0.le hH.2.le _
  have hsq : 0 < H^2 := by positivity
  constructor
  · change 3 / 4 < (H - u * E) / H^2 ∧ (H - u * E) / H^2 < 3 / 2
    rw [lt_div_iff₀ hsq, div_lt_iff₀ hsq]
    obtain ⟨he₁, he₂⟩ := abs_le.mp huE
    constructor <;> linarith [hH.1, hH.2]
  · have hb := base_pos v
    have hbase := one_le_base v
    have hnum1 : |2 * u / stripBase v| ≤ 1 / 4 := by
      rw [abs_div, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num), abs_of_pos hb]
      exact (div_le_iff₀ hb).2 (by linarith)
    have hnum2 : |1 + u^2 / stripBase v| ≤ 65 / 64 := by
      rw [abs_of_nonneg (by positivity)]
      have hpow := pow_le_pow_left₀ (abs_nonneg _) hu' 2
      rw [sq_abs] at hpow
      have hd : u^2 / stripBase v ≤ 1 / 64 := (div_le_iff₀ hb).2 (by linarith)
      linarith
    change |(2 * u / stripBase v * H - (1 + u ^ 2 / stripBase v) * E) / H^2| < 1
    rw [abs_div, abs_of_pos hsq, div_lt_iff₀ hsq, one_mul]
    calc
      _ ≤ |2 * u / stripBase v * H| + |(1 + u^2 / stripBase v) * E| := abs_sub _ _
      _ ≤ (1 / 4 : ℝ) * (17 / 16) + (65 / 64) * (9 / 16) := by
        simp only [abs_mul, abs_of_pos hH0]
        exact add_le_add (mul_le_mul hnum1 hH.2.le hH0.le (by norm_num))
          (mul_le_mul hnum2 hE (abs_nonneg _) (by norm_num))
      _ < _ := by linarith

private theorem deriv_stripEquation {n : ℕ} {u y : ℝ} (hu : u ∈ strip) :
    HasDerivAt (fun x => stripEquation n x y)
      (∑ j ∈ range n,
        (2 * heightWeight n y j ^ 2 * oddSlope (poleHeight n j / y) u +
          (asymmetry j : ℝ) * heightWeight n y j * evenSlope (poleHeight n j / y) u)) u := by
  apply HasDerivAt.fun_sum
  intro j _
  unfold stripSummand heightWeight
  exact ((hasDerivAt_oddFactor hu _).const_mul _).add ((hasDerivAt_evenFactor hu _).const_mul _)

/-- Joint analyticity near any point of the strip at a positive height. The
implicit parameter is height, so the coordinates here are `(y,u)`. -/
theorem stripEquation_analyticAt {n : ℕ} {y u : ℝ} (hy : 0 < y) (hu : u ∈ strip) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => stripEquation n p.2 p.1) (y,u) := by
  unfold stripEquation
  apply Finset.analyticAt_fun_sum
  intro j _
  let v : ℝ × ℝ → ℝ := fun p => poleHeight n j / p.1
  have hv : AnalyticAt ℝ v (y,u) := analyticAt_const.div analyticAt_fst hy.ne'
  have hu' : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) (y,u) := analyticAt_snd
  have hb : AnalyticAt ℝ (fun p => stripBase (v p)) (y,u) :=
    analyticAt_const.add (hv.pow 2)
  have hbn : stripBase (v (y,u)) ≠ 0 := (base_pos _).ne'
  have hq : AnalyticAt ℝ (fun p => stripQuadratic (v p)) (y,u) :=
    (analyticAt_const.mul (analyticAt_const.sub (hv.pow 2))).div (hb.pow 2) (pow_ne_zero _ hbn)
  have h4 : AnalyticAt ℝ (fun p => stripQuartic (v p)) (y,u) := (hb.pow 2).inv (pow_ne_zero _ hbn)
  have hd : AnalyticAt ℝ (fun p => 1 + stripError (v p) p.2) (y,u) :=
    analyticAt_const.add ((hq.mul (hu'.pow 2)).add (h4.mul (hu'.pow 4)))
  have hdn : 1 + stripError (v (y,u)) u ≠ 0 := by linarith [(normalized_bounds hu (v (y,u))).1]
  have hw : AnalyticAt ℝ (fun p => stripWeight (v p)) (y,u) := hv.div hb hbn
  exact ((analyticAt_const.mul (hw.pow 2)).mul (hu'.div hd hdn)).add
    ((analyticAt_const.mul hw).mul ((analyticAt_const.add ((hu'.pow 2).div hb hbn)).div hd hdn))

/-- The strict lower and upper bounds for the partial derivative in the paper. -/
theorem strip_derivative_bounds {n : ℕ} (hn : 2 ≤ n) {u y : ℝ} (hu : u ∈ strip)
    (hy : y ∈ Icc (poleHeight n 0) 1) :
    let V := ∑ j ∈ range n, heightWeight n y j ^ 2
    (3 / 2 - 5 / 32) * V < deriv (fun x => stripEquation n x y) u ∧
      deriv (fun x => stripEquation n x y) u < (3 + 5 / 32) * V := by
  have hy' := (poleHeight_pos n 0).trans_le hy.1
  have hsum := sum_weights_lt_five_squares hn hy
  let w := heightWeight n y
  let a := fun j => (asymmetry j : ℝ) * w j * evenSlope (poleHeight n j / y) u
  have hpert (j : ℕ) : |a j| ≤ 1 / 32 * w j := by
    dsimp [a]
    rw [abs_mul, abs_mul, abs_asymmetry_real, abs_of_pos (heightWeight_pos hy')]
    exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (heightWeight_pos hy').le)
      (factor_slope_bounds hu _).2.le
  have hpertSum : |∑ j ∈ range n, a j| ≤ (1 / 32) * ∑ j ∈ range n, w j := by
    rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hpert j)
  have hlow : (3 / 2) * ∑ j ∈ range n, w j ^ 2 ≤
      ∑ j ∈ range n, 2 * w j ^ 2 * oddSlope (poleHeight n j / y) u := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    calc
      _ = (2 * w j ^ 2) * (3 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (factor_slope_bounds hu _).1.1.le (by positivity)
  have hhigh : (∑ j ∈ range n, 2 * w j ^ 2 * oddSlope (poleHeight n j / y) u) ≤
      3 * ∑ j ∈ range n, w j ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    calc
      _ ≤ (2 * w j ^ 2) * (3 / 2) :=
        mul_le_mul_of_nonneg_left (factor_slope_bounds hu _).1.2.le (by positivity)
      _ = _ := by ring
  rw [(deriv_stripEquation (n := n) (y := y) hu).deriv, sum_add_distrib]
  obtain ⟨h₁, h₂⟩ := abs_le.mp hpertSum
  change (∑ k ∈ range n, w k) < 5 * ∑ k ∈ range n, w k ^ 2 at hsum
  dsimp only
  change (3 / 2 - 5 / 32) * (∑ j ∈ range n, w j ^ 2) < _ + ∑ j ∈ range n, a j ∧
    _ + ∑ j ∈ range n, a j < (3 + 5 / 32) * ∑ j ∈ range n, w j ^ 2
  constructor <;> linarith

private theorem positive_square_sum {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : 0 < y) :
    0 < ∑ j ∈ range n, heightWeight n y j ^ 2 :=
  sum_pos' (fun _ _ => sq_nonneg _) ⟨0, mem_range.mpr (by omega), sq_pos_of_pos (heightWeight_pos hy)⟩

theorem positive_strip_derivative {n : ℕ} (hn : 2 ≤ n) {u y : ℝ} (hu : u ∈ strip)
    (hy : y ∈ Icc (poleHeight n 0) 1) : 0 < deriv (fun x => stripEquation n x y) u := by
  exact (mul_pos (by norm_num) (positive_square_sum hn ((poleHeight_pos n 0).trans_le hy.1))).trans
    (strip_derivative_bounds hn hu hy).1

private theorem stripEquation_at_zero (n : ℕ) (y : ℝ) :
    stripEquation n 0 y = ∑ j ∈ range n, (asymmetry j : ℝ) * heightWeight n y j := by
  simp [stripEquation, stripSummand, stripOddFactor, stripEvenFactor, stripError, heightWeight]

private theorem abs_stripEquation_at_zero {n : ℕ} {y : ℝ} (hy : 0 < y) :
    |stripEquation n 0 y| ≤ (1 / 32) * ∑ j ∈ range n, heightWeight n y j := by
  rw [stripEquation_at_zero, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
    rw [abs_mul, abs_asymmetry_real, abs_of_pos (heightWeight_pos hy)])

private theorem mvt_strip {n : ℕ} {y a b : ℝ} (ha : a ∈ strip) (hb : b ∈ strip) (hab : a < b) :
    ∃ c ∈ Ioo a b, deriv (fun u => stripEquation n u y) c =
      (stripEquation n b y - stripEquation n a y) / (b - a) := by
  have hs : Icc a b ⊆ strip := fun x hx => ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  exact exists_deriv_eq_slope _ hab
    (fun _ hx => (deriv_stripEquation (hs hx)).continuousAt.continuousWithinAt)
    (fun _ hx => (deriv_stripEquation (hs ⟨hx.1.le, hx.2.le⟩)).differentiableAt.differentiableWithinAt)

private theorem left_mem_strip : (-(1 / 8 : ℝ)) ∈ strip := ⟨le_rfl, by norm_num⟩
private theorem right_mem_strip : (1 / 8 : ℝ) ∈ strip := ⟨by norm_num, le_rfl⟩
private theorem zero_mem_strip : (0 : ℝ) ∈ strip := ⟨by norm_num, by norm_num⟩

/-- The frozen strip has opposite endpoint signs at every height in the entire interval. -/
theorem strip_endpoint_signs {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (hy : y ∈ Icc (poleHeight n 0) 1) :
    stripEquation n (-(1 / 8)) y < 0 ∧ 0 < stripEquation n (1 / 8) y := by
  let V := ∑ j ∈ range n, heightWeight n y j ^ 2
  have hV : 0 < V := positive_square_sum hn ((poleHeight_pos n 0).trans_le hy.1)
  have hzero : |stripEquation n 0 y| < (5 / 32) * V := by
    apply (abs_stripEquation_at_zero ((poleHeight_pos n 0).trans_le hy.1)).trans_lt
    linarith [sum_weights_lt_five_squares hn hy]
  have ⟨h₁, h₂⟩ := abs_lt.mp hzero
  obtain ⟨c₁, hc₁, hL⟩ := mvt_strip (n := n) (y := y) left_mem_strip zero_mem_strip (by norm_num)
  obtain ⟨c₂, hc₂, hR⟩ := mvt_strip (n := n) (y := y) zero_mem_strip right_mem_strip (by norm_num)
  have hlow₁ := (strip_derivative_bounds hn (show c₁ ∈ strip from
    ⟨hc₁.1.le, hc₁.2.le.trans zero_mem_strip.2⟩) hy).1
  have hlow₂ := (strip_derivative_bounds hn (show c₂ ∈ strip from
    ⟨zero_mem_strip.1.trans hc₂.1.le, hc₂.2.le⟩) hy).1
  rw [hL, lt_div_iff₀ (by norm_num)] at hlow₁
  rw [hR, lt_div_iff₀ (by norm_num)] at hlow₂
  change (3 / 2 - 5 / 32) * V * _ < _ at hlow₁ hlow₂
  constructor <;> linarith

/-- The §4 zero exists and is unique in the open strip at each admissible height. -/
theorem existsUnique_strip_zero {n : ℕ} (hn : 2 ≤ n) {y : ℝ}
    (hy : y ∈ Icc (poleHeight n 0) 1) :
    ∃! u : ℝ, u ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8) ∧ stripEquation n u y = 0 := by
  have hcont : ContinuousOn (fun u => stripEquation n u y) strip :=
    fun _ hu => (deriv_stripEquation hu).continuousAt.continuousWithinAt
  have hmono := strictMonoOn_of_deriv_pos (D := strip) (convex_Icc ..) hcont
    (fun _ hx => positive_strip_derivative hn (interior_subset hx) hy)
  have hsign := strip_endpoint_signs hn hy
  obtain ⟨u, hu, heq⟩ := intermediate_value_Ioo (a := (-(1 / 8 : ℝ))) (b := 1 / 8)
    (by norm_num) hcont hsign
  exact ⟨u, ⟨hu, heq⟩, fun v hv =>
    hmono.injOn (Ioo_subset_Icc_self hv.1) (Ioo_subset_Icc_self hu) (hv.2.trans heq.symm)⟩

private theorem tail_signal_bound (n j : ℕ) (f : ℕ → ℕ) (k : ℕ)
    (h : (∑ i ∈ range k, heightWeight n (poleHeight n j) (f i)) ≤ 1 / 15) :
    |∑ i ∈ range k, (asymmetry (f i) : ℝ) * heightWeight n (poleHeight n j) (f i)| ≤ 1 / 480 := by
  calc
    _ ≤ ∑ i ∈ range k, |(asymmetry (f i) : ℝ) * heightWeight n (poleHeight n j) (f i)| :=
      abs_sum_le_sum_abs _ _
    _ = (1 / 32) * ∑ i ∈ range k, heightWeight n (poleHeight n j) (f i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [abs_mul, abs_asymmetry_real, abs_of_pos (heightWeight_pos (poleHeight_pos _ _))]
    _ ≤ _ := by linarith

/-- Signal at the imaginary axis above every pole radius, with the actual alternating sign. -/
theorem sample_signal {n j : ℕ} (hj : j < n) :
    1 / 96 < alternator j * stripEquation n 0 (poleHeight n j) := by
  obtain ⟨h₁, h₂, _, _⟩ := sample_tail_bounds n j
  rw [stripEquation_at_zero, sum_range_at_sample _ hj, weight_at_center, asymmetry_cast_real]
  let L := ∑ i ∈ range j, (asymmetry (j - 1 - i) : ℝ) * heightWeight n (poleHeight n j) (j - 1 - i)
  let R := ∑ i ∈ range (n - (j + 1)),
    (asymmetry (j + 1 + i) : ℝ) * heightWeight n (poleHeight n j) (j + 1 + i)
  have hL : |L| ≤ 1 / 480 := tail_signal_bound _ _ _ _ h₁
  have hR : |R| ≤ 1 / 480 := tail_signal_bound _ _ _ _ h₂
  have hsc {r : ℝ} (h : |r| ≤ 1 / 480) : -(1 / 480 : ℝ) ≤ alternator j * r := by
    have h' : |alternator j * r| ≤ 1 / 480 := by simpa [abs_mul, abs_alternator] using h
    exact (abs_le.mp h').1
  change 1 / 96 < alternator j * (L + alternator j / 32 * (1 / 2) + R)
  have hs := alternator_sq j
  nlinarith [hsc hL, hsc hR]

/-- The offset of the actual strip zero at each sample exceeds `1/96` in the
opposite direction to the asymmetry. This is an oscillation estimate, not a simple
zero count for the phase-weighted residue. -/
theorem sample_offset {n j : ℕ} (hn : 2 ≤ n) (hj : j < n) {u : ℝ} (hu : u ∈ strip)
    (hz : stripEquation n u (poleHeight n j) = 0) :
    1 / 96 < -(alternator j) * u := by
  let y := poleHeight n j
  have hy := poleHeight_mem hj
  have slope_lt {c : ℝ} (hc : c ∈ strip) : deriv (fun u => stripEquation n u y) c < 1 := by
    apply (strip_derivative_bounds hn hc hy).2.trans
    linarith [sample_square_sum_le hj]
  have hs := sample_signal hj
  have hne : u ≠ 0 := by
    intro eq
    rw [eq] at hz
    rw [hz, mul_zero] at hs
    norm_num at hs
  obtain ⟨c, hc, hEq⟩ : ∃ c ∈ strip,
      stripEquation n 0 y = -u * deriv (fun x => stripEquation n x y) c := by
    rcases lt_or_gt_of_ne hne with hn | hp
    · obtain ⟨c, hc, he⟩ := mvt_strip (n := n) (y := y) hu zero_mem_strip hn
      rw [eq_div_iff (sub_ne_zero.mpr hne.symm), hz] at he
      refine ⟨c, ⟨hu.1.trans hc.1.le, hc.2.le.trans zero_mem_strip.2⟩, ?_⟩
      linarith
    · obtain ⟨c, hc, he⟩ := mvt_strip (n := n) (y := y) zero_mem_strip hu hp
      rw [eq_div_iff (sub_ne_zero.mpr hne), hz] at he
      refine ⟨c, ⟨zero_mem_strip.1.trans hc.1.le, hc.2.le.trans hu.2⟩, ?_⟩
      linarith
  have hpos := positive_strip_derivative hn hc hy
  have hlt := slope_lt hc
  change 1 / 96 < alternator j * stripEquation n 0 y at hs
  rw [hEq, ← mul_assoc, mul_neg, ← neg_mul] at hs
  have hM : 0 < -(alternator j) * u := pos_of_mul_pos_left (by linarith) hpos.le
  nlinarith [mul_pos hM (sub_pos.mpr hlt)]

/-- The upper-half-plane coordinate used to find the inverse branch, `w = y (u+i)`. -/
def stripPoint (u y : ℝ) : ℂ := (y : ℂ) * ((u : ℂ) + Complex.I)

@[simp] theorem stripPoint_im (u y : ℝ) : (stripPoint u y).im = y := by
  simp [stripPoint, Complex.mul_im]

@[simp] theorem stripPoint_re (u y : ℝ) : (stripPoint u y).re = y * u := by
  simp [stripPoint, Complex.mul_re]

private def pairValue (α v u : ℝ) : ℂ :=
  (2 * (v : ℂ) * ((v : ℂ) + (α : ℂ) * ((u : ℂ) + Complex.I))) /
    (((u : ℂ) + Complex.I)^2 - (v : ℂ)^2)

private theorem scale_pair {r α y u : ℝ} (hy : 0 < y) :
    (1 + (α : ℂ)) * (r : ℂ) / (stripPoint u y - (r : ℂ)) -
      (1 - (α : ℂ)) * (r : ℂ) / (stripPoint u y + (r : ℂ)) = pairValue α (r / y) u := by
  have hcy : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  let z := (u : ℂ) + Complex.I
  let v := (r : ℂ) / (y : ℂ)
  have hm : z - v ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [z, v, ← Complex.ofReal_div] at hi
  have hp : z + v ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [z, v, ← Complex.ofReal_div] at hi
  have hr : (r : ℂ) = (y : ℂ) * v := by dsimp [v]; field_simp
  simp only [pairValue, Complex.ofReal_div]
  change (1 + (α : ℂ)) * (r : ℂ) / ((y : ℂ) * z - r) -
    (1 - (α : ℂ)) * (r : ℂ) / ((y : ℂ) * z + r) =
      2 * v * (v + (α : ℂ) * z) / (z^2 - v^2)
  rw [hr, ← mul_sub, ← mul_add, sq_sub_sq]
  field_simp
  ring

private theorem normSq_pairDen (v u : ℝ) :
    Complex.normSq (((u : ℂ) + Complex.I)^2 - (v : ℂ)^2) = stripBase v ^ 2 * (1 + stripError v u) := by
  have hb := (base_pos v).ne'
  simp only [Complex.normSq_apply, pow_two ((u : ℂ) + Complex.I), pow_two (v : ℂ), Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, mul_one, add_zero,
    zero_add, sub_zero, stripError]
  unfold stripQuadratic stripQuartic
  field_simp
  unfold stripBase
  ring

private theorem pairValue_im {α v u : ℝ} (hu : u ∈ strip) :
    -(pairValue α v u).im / 2 = stripSummand α v u := by
  have hb := (base_pos v).ne'
  have hd : 1 + stripError v u ≠ 0 := by linarith [(normalized_bounds hu v).1]
  rw [pairValue, Complex.div_im, normSq_pairDen]
  simp only [pow_two ((u : ℂ) + Complex.I), pow_two (v : ℂ), Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_zero,
    stripSummand, stripWeight, stripOddFactor, stripEvenFactor]
  have hbase : 1 + v^2 = stripBase v := rfl
  rw [hbase]
  field_simp
  unfold stripBase
  ring

/-- An exact identity on the frozen rational function `g`, not a model for its strip signal. -/
theorem stripEquation_eq_im {n : ℕ} {u y : ℝ} (hu : u ∈ strip) (hy : 0 < y) :
    stripEquation n u y = -(inverseFunction n (stripPoint u y)).im / 2 := by
  have hG : inverseFunction n (stripPoint u y) =
      ∑ j ∈ range n, pairValue (asymmetry j : ℝ) (poleHeight n j / y) u := by
    unfold inverseFunction
    apply sum_congr rfl
    intro j _
    simpa only [poleHeight, Complex.ofReal_ratCast] using scale_pair (r := (radius n j : ℝ)) (α := (asymmetry j : ℝ)) (u := u) hy
  have hsum (f : ℕ → ℂ) : (∑ j ∈ range n, f j).im = ∑ j ∈ range n, (f j).im :=
    map_sum Complex.imAddGroupHom f _
  rw [hG, hsum, ← sum_neg_distrib, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl (fun _ _ => (pairValue_im hu).symm.trans (div_eq_mul_inv _ _))

end SingleResidueQuartic.Lower
