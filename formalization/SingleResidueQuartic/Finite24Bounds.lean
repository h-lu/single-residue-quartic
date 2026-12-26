module

public import SingleResidueQuartic.Finite24Fiber
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact rational coefficient majorants for the finite certificate

The coefficient majorants are the paper's sums of absolute rational real
and imaginary parts, not machine-float estimates. They are sound on
complex polydisks, including the wider complex transverse disk required
later by the quantitative return argument.
-/

@[expose] public section
namespace SingleResidueQuartic.Finite24

open scoped Table Polynomial
open Table

def magnitude (q : QI) : ℚ := |q.re|+|q.im|

theorem norm_toComplex_le (q : QI) : ‖toComplex q‖ ≤ (magnitude q : ℝ) := by
  simpa [magnitude] using (Complex.norm_le_abs_re_add_abs_im (toComplex q))

theorem magnitude_nonneg (q : QI) : 0 ≤ magnitude q :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The unscaled paper norm, for arbitrary nonnegative radii. -/
def majorant (p : Table) (rz ru : ℚ) : ℚ :=
  (p.map fun m => magnitude m.c * rz^m.x * ru^m.y).sum

theorem norm_eval_le_majorant (p : Table) {rz ru : ℚ} (hrz : 0 ≤ rz) (_hru : 0 ≤ ru)
    {z u : ℂ} (hz : ‖z‖ ≤ (rz : ℝ)) (hu : ‖u‖ ≤ (ru : ℝ)) :
    ‖eval toComplex z u p‖ ≤ (majorant p rz ru : ℝ) := by
  induction p with
  | nil => simp [majorant]
  | cons m p ih =>
    have hm : ‖evalTerm toComplex z u m‖ ≤
        ((magnitude m.c*rz^m.x*ru^m.y : ℚ) : ℝ) := by
      simp only [evalTerm, norm_mul, norm_pow, Rat.cast_mul, Rat.cast_pow]
      have hz' := pow_le_pow_left₀ (norm_nonneg z) hz m.x
      have hu' := pow_le_pow_left₀ (norm_nonneg u) hu m.y
      have hm' : 0 ≤ (magnitude m.c : ℝ) := by exact_mod_cast magnitude_nonneg m.c
      have hrz' : 0 ≤ (rz : ℝ) := by exact_mod_cast hrz
      exact mul_le_mul (mul_le_mul (norm_toComplex_le _) hz' (by positivity) hm')
        hu' (by positivity) (by positivity)
    simp only [eval_cons, majorant, List.map_cons, List.sum_cons, Rat.cast_add] at *
    exact (norm_add_le ..).trans (add_le_add hm ih)

def tubeQ : ℚ := 1/2^32
def Bdiff : Table := Bf-Bmid

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Both the exact real-bracket coefficient bound and the stronger bound
needed on the complex tube are checked from the same finite restrictions. -/
theorem real_bracket_coefficient_bound : majorant Bdiff (9/8) widthQ < 1/10000 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem tube_lower_coefficient_bound :
    (1/10000-majorant Bdiff (9/8) tubeQ)/(9/8)^6 > 1/2^20 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem tube_B_coefficient_bound : majorant Bf (9/8) tubeQ/(7/8)^6 < 2^40 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem tube_A_coefficient_bound : majorant Af (9/8) tubeQ/(7/8)^6 < 2^40 := by
  decide +kernel

theorem real_bracket_norm_bound {z u : ℂ} (hz : ‖z‖ ≤ (9/8:ℝ))
    (hu : ‖u‖ ≤ (widthQ : ℝ)) :
    ‖eval toComplex z u Bf-eval toComplex z u Bmid‖ < (1/10000:ℝ) := by
  rw [← eval_sub]
  have hb := norm_eval_le_majorant Bdiff (rz := 9/8) (ru := widthQ) (z := z) (u := u)
    (by norm_num) (by norm_num [widthQ]) (by simpa using hz) hu
  have h := (Rat.cast_lt (K := ℝ)).mpr real_bracket_coefficient_bound
  exact hb.trans_lt (by simpa using h)

end SingleResidueQuartic.Finite24
