module

public import SingleResidueQuartic.Finite24Bounds
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Uniform reference separation and the actual moving disk

The four midpoint roots are separated from the w-annulus by more than
1/10. We transfer multiplicity one to the *unscaled* physical circle
|Z|=sqrt(1+ηt) using the pinned Rouché theorem. This is a finite-η argument.
-/

@[expose] public section

namespace SingleResidueQuartic.Finite24

open Table Set Metric
open scoped Table Polynomial

/-- Exact rational evaluation, identified with complex evaluation by the
coefficient embedding. -/
def evalQ (p : Table) (z u : QI) : QI := eval (RingHom.id QI) z u p

theorem map_evalQ (p : Table) (z u : QI) :
    toComplex (evalQ p z u) = eval toComplex (toComplex z) (toComplex u) p := by
  simpa [evalQ] using (map_eval (RingHom.id QI) toComplex z u p)

/-- The finite table as a polynomial in Z at an arbitrary complex u. -/
noncomputable def atInput (p : Table) (u : ℂ) : Polynomial ℂ :=
  eval (Polynomial.C.comp toComplex) Polynomial.X (Polynomial.C u) p

@[simp] theorem eval_atInput (p : Table) (u z : ℂ) :
    (atInput p u).eval z = eval toComplex z u p := by
  have h := map_eval (Polynomial.C.comp toComplex) (Polynomial.evalRingHom z)
    Polynomial.X (Polynomial.C u) p
  have he : (Polynomial.evalRingHom z).comp (Polynomial.C.comp toComplex) = toComplex := by
    ext a
    simp
  simpa [atInput, he] using h

theorem derivative_atInput (p : Table) (u : ℂ) :
    (atInput p u).derivative = atInput (dx p) u := by
  induction p with
  | nil => simp [atInput, dx]
  | cons m p ih =>
    have hc : (Polynomial.C.comp toComplex) ((m.x : QI) * m.c) =
        (m.x : Polynomial ℂ) * (Polynomial.C.comp toComplex) m.c := by simp
    simp only [atInput, dx, List.map_cons, eval_cons, evalTerm, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_C, RingHom.comp_apply, zero_mul,
      zero_add, Polynomial.derivative_X, Polynomial.derivative_pow, mul_zero, add_zero] at *
    rw [ih, hc, Polynomial.C_eq_natCast]
    ring

noncomputable section

def w (z : ℂ) : ℂ := 2*Complex.I+(R : ℂ)*z

def zMidQ : QI := ⟨0,-14/15⟩
def zMid : ℂ := toComplex zMidQ

theorem w_mid : w zMid = Complex.I/4 := by
  apply Complex.ext <;> norm_num [w, zMid, zMidQ, R, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.normSq_apply]

theorem norm_zMid : ‖zMid‖ = (14/15:ℝ) := by
  rw [show zMid = -(14/15:ℂ)*Complex.I by
    apply Complex.ext <;> norm_num [zMid, zMidQ, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]]
  rw [norm_mul, Complex.norm_I, mul_one, norm_neg, norm_div]
  norm_num

theorem eval_W (z u : ℂ) : eval toComplex z u W = w z := by
  have hc : toComplex (⟨0,2⟩ : QI) = 2 * Complex.I := by
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]
  simp [W, w, hc]

theorem Bmid_formula (z u : ℂ) :
    eval toComplex z u Bmid = -((w z)^2+1/16)*((w z)^2+(15/512)*w z-1/16) := by
  simp only [Bmid, B0, B1, eval_add, eval_sub, eval_mul, eval_pow, eval_neg, eval_real,
    toComplex_real, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat, eval_W]
  ring

def rootPlus : ℝ := (-15+Real.sqrt 65761)/1024
def rootMinus : ℝ := (-15-Real.sqrt 65761)/1024

private theorem real_root_sum : rootPlus+rootMinus = -15/512 := by
  unfold rootPlus rootMinus
  ring

private theorem real_root_prod : rootPlus*rootMinus = -1/16 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 65761)
  unfold rootPlus rootMinus
  nlinarith

theorem Bmid_factor (z u : ℂ) :
    eval toComplex z u Bmid =
      -(w z-Complex.I/4)*(w z+Complex.I/4)*
        (w z-(rootPlus:ℂ))*(w z-(rootMinus:ℂ)) := by
  rw [Bmid_formula]
  have hi : (w z-Complex.I/4)*(w z+Complex.I/4) = (w z)^2+1/16 := by
    linear_combination -(1/16:ℂ)*Complex.I_sq
  have hs : (rootPlus:ℂ)+(rootMinus:ℂ) = -15/512 := by exact_mod_cast real_root_sum
  have hp : (rootPlus:ℂ)*(rootMinus:ℂ) = -1/16 := by exact_mod_cast real_root_prod
  have hq : (w z-(rootPlus:ℂ))*(w z-(rootMinus:ℂ)) =
      (w z)^2+(15/512)*w z-1/16 := by
    linear_combination -(w z)*hs+hp
  rw [← hi, ← hq]
  ring

theorem w_radius (z : ℂ) : ‖w z-2*Complex.I‖ = (R:ℝ)*‖z‖ := by
  rw [show w z-2*Complex.I=(R:ℂ)*z by unfold w; ring, norm_mul]
  simp [R]

private theorem norm_near_diff : ‖(Complex.I/4 : ℂ)-2*Complex.I‖ = (7/4:ℝ) := by
  rw [show (Complex.I/4 : ℂ)-2*Complex.I=-(7/4:ℂ)*Complex.I by ring,
    norm_mul, Complex.norm_I, mul_one, norm_neg, norm_div]
  norm_num

private theorem norm_far_diff : ‖(-Complex.I/4 : ℂ)-2*Complex.I‖ = (9/4:ℝ) := by
  rw [show (-Complex.I/4 : ℂ)-2*Complex.I=-(9/4:ℂ)*Complex.I by ring,
    norm_mul, Complex.norm_I, mul_one, norm_neg, norm_div]
  norm_num

private theorem imag_w_lower {z : ℂ} (hz : (R:ℝ)*‖z‖ < 19/10) :
    (1/10:ℝ) < (w z).im := by
  have hi := Complex.abs_im_le_norm (w z-2*Complex.I)
  rw [w_radius] at hi
  have hn := (neg_le_abs (w z-2*Complex.I).im).trans hi
  simp [Complex.sub_im, Complex.mul_im] at hn
  linarith

theorem midpoint_separation {z u : ℂ}
    (hlo : (37/20:ℝ) < (R:ℝ)*‖z‖) (hhi : (R:ℝ)*‖z‖ < 19/10) :
    (1/10000:ℝ) < ‖eval toComplex z u Bmid‖ := by
  have ha : (1/10:ℝ) < ‖w z-Complex.I/4‖ := by
    have h := dist_triangle (w z) (Complex.I/4) (2*Complex.I)
    simp only [dist_eq_norm, w_radius, norm_near_diff] at h
    linarith
  have hb : (1/10:ℝ) < ‖w z+Complex.I/4‖ := by
    have h := dist_triangle (-Complex.I/4) (w z) (2*Complex.I)
    simp only [dist_eq_norm, w_radius, norm_far_diff] at h
    rw [norm_sub_rev, show w z-(-Complex.I/4)=w z+Complex.I/4 by ring] at h
    linarith
  have hc (a : ℝ) : (1/10:ℝ) < ‖w z-(a:ℂ)‖ := by
    have h := Complex.abs_im_le_norm (w z-(a:ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
    exact (imag_w_lower hhi).trans_le ((le_abs_self _).trans h)
  rw [Bmid_factor]
  simp only [norm_mul, norm_neg]
  calc
    (1/10000:ℝ) = (1/10:ℝ)*(1/10)*(1/10)*(1/10) := by norm_num
    _ < _ := by gcongr <;> exact hc _

theorem midpoint_unique {z u : ℂ}
    (hz : (R:ℝ)*‖z‖ < 19/10) (h0 : eval toComplex z u Bmid = 0) :
    z = zMid := by
  rw [Bmid_factor] at h0
  simp only [mul_eq_zero, neg_eq_zero, sub_eq_zero] at h0
  rcases h0 with ((h | h) | h) | h
  · have hm := w_mid
    have hR : (R:ℂ) ≠ 0 := by norm_num [R]
    unfold w at h hm
    apply (mul_left_cancel₀ hR)
    linear_combination h-hm
  · have h' : w z=-Complex.I/4 := by linear_combination h
    rw [← w_radius, h', norm_far_diff] at hz
    norm_num at hz
  · have h' := imag_w_lower hz
    rw [h, Complex.ofReal_im] at h'
    norm_num at h'
  · have h' := imag_w_lower hz
    rw [h, Complex.ofReal_im] at h'
    norm_num at h'

end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem midpoint_center_re : (evalQ Bmid 0 0).re < -1 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem midpoint_derivative_nonzero : evalQ (dx Bmid) zMidQ 0 ≠ 0 := by
  decide +kernel

end SingleResidueQuartic.Finite24
