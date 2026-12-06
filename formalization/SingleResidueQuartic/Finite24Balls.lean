module

public import SingleResidueQuartic.Finite24Windows
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sound rational complex balls

All radii and centers are exact rationals. The inverse bound uses the
maximum of the absolute real/imaginary center coordinates as a lower
bound for its complex norm. Thus no floating-point or square-root
rounding assumption enters the residue certificate.
-/

@[expose] public section
namespace SingleResidueQuartic.Finite24

open Table
open scoped Table

def qInv (q : QI) : QI :=
  ⟨q.re/(q.re^2+q.im^2), -q.im/(q.re^2+q.im^2)⟩

@[simp] theorem toComplex_qInv (q : QI) : toComplex (qInv q) = (toComplex q)⁻¹ := by
  apply Complex.ext <;> simp [qInv, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, pow_two]

structure ComplexBall where
  center : QI
  radius : ℚ

namespace ComplexBall

def Contains (b : ComplexBall) (z : ℂ) : Prop :=
  ‖z-toComplex b.center‖ ≤ (b.radius:ℝ)

def apart (b : ComplexBall) : Prop := b.radius < lowerMagnitude b.center

def add (a b : ComplexBall) : ComplexBall := ⟨a.center+b.center, a.radius+b.radius⟩
def neg (a : ComplexBall) : ComplexBall := ⟨-a.center, a.radius⟩
def sub (a b : ComplexBall) : ComplexBall := add a (neg b)

def mul (a b : ComplexBall) : ComplexBall :=
  ⟨a.center*b.center, magnitude a.center*b.radius+magnitude b.center*a.radius+a.radius*b.radius⟩

def inv (a : ComplexBall) : ComplexBall :=
  ⟨qInv a.center, a.radius/(lowerMagnitude a.center*(lowerMagnitude a.center-a.radius))⟩

def div (a b : ComplexBall) : ComplexBall := mul a (inv b)

def realLower (a : ComplexBall) : ℚ := a.center.re-a.radius
def realUpper (a : ComplexBall) : ℚ := a.center.re+a.radius

theorem radius_nonneg {b : ComplexBall} {z : ℂ} (h : b.Contains z) : (0:ℝ) ≤ b.radius :=
  (norm_nonneg _).trans h

theorem add_contains {a b : ComplexBall} {x y : ℂ} (hx : a.Contains x) (hy : b.Contains y) :
    (add a b).Contains (x+y) := by
  change ‖x+y-toComplex (a.center+b.center)‖ ≤ ((a.radius+b.radius:ℚ):ℝ)
  rw [map_add,Rat.cast_add,show x+y-(toComplex a.center+toComplex b.center) =
    (x-toComplex a.center)+(y-toComplex b.center) by ring]
  exact (norm_add_le ..).trans (add_le_add hx hy)

theorem neg_contains {a : ComplexBall} {x : ℂ} (hx : a.Contains x) :
    (neg a).Contains (-x) := by
  change ‖-x-toComplex (-a.center)‖ ≤ (a.radius:ℝ)
  rw [map_neg,show -x - -toComplex a.center=-(x-toComplex a.center) by ring,norm_neg]
  exact hx

theorem sub_contains {a b : ComplexBall} {x y : ℂ} (hx : a.Contains x) (hy : b.Contains y) :
    (sub a b).Contains (x-y) := by
  rw [sub_eq_add_neg]
  exact add_contains hx (neg_contains hy)

theorem mul_contains {a b : ComplexBall} {x y : ℂ} (hx : a.Contains x) (hy : b.Contains y) :
    (mul a b).Contains (x*y) := by
  let c := toComplex a.center
  let d := toComplex b.center
  have hc := norm_toComplex_le a.center
  have hd := norm_toComplex_le b.center
  have ha := radius_nonneg hx
  have hb := radius_nonneg hy
  change ‖x*y-toComplex (a.center*b.center)‖ ≤ _
  rw [map_mul]
  change ‖x*y-c*d‖ ≤ _
  rw [show x*y-c*d=c*(y-d)+(x-c)*d+(x-c)*(y-d) by ring]
  simp only [mul,Rat.cast_add,Rat.cast_mul]
  apply (norm_add_le ..).trans
  apply add_le_add
  · apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul hc hy (norm_nonneg _) (by exact Rat.cast_nonneg.mpr (magnitude_nonneg a.center)))
      (by rw [mul_comm (magnitude b.center:ℝ)]; exact mul_le_mul hx hd (norm_nonneg _) ha)
  · rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) ha

theorem point_ne_zero {a : ComplexBall} {x : ℂ} (hx : a.Contains x) (ha : a.apart) :
    x ≠ 0 := by
  have hh := lowerMagnitude_le_norm a.center
  have hlt : (a.radius:ℝ)<(lowerMagnitude a.center:ℝ) := (Rat.cast_lt (K := ℝ)).mpr ha
  intro h
  rw [Contains,h,zero_sub,norm_neg] at hx
  linarith

theorem inv_contains {a : ComplexBall} {x : ℂ} (hx : a.Contains x) (ha : a.apart) :
    (inv a).Contains x⁻¹ := by
  let c := toComplex a.center
  let L : ℝ := lowerMagnitude a.center
  let r : ℝ := a.radius
  have hl : L ≤ ‖c‖ := lowerMagnitude_le_norm a.center
  have hr : 0 ≤ r := radius_nonneg hx
  have hrl : r<L := (Rat.cast_lt (K := ℝ)).mpr ha
  have hxp : L-r ≤ ‖x‖ := by
    have hh := norm_le_insert' c x
    rw [norm_sub_rev] at hh
    change ‖x-c‖ ≤ r at hx
    linarith
  have hc0 : c ≠ 0 := norm_pos_iff.mp ((show 0<L by linarith).trans_le hl)
  have hx0 := point_ne_zero hx ha
  change ‖x⁻¹-toComplex (qInv a.center)‖ ≤ _
  rw [toComplex_qInv]
  change ‖x⁻¹-c⁻¹‖ ≤ _
  rw [show x⁻¹-c⁻¹=(c-x)/(x*c) by field_simp, norm_div, norm_sub_rev, norm_mul]
  simp only [inv,Rat.cast_div,Rat.cast_mul,Rat.cast_sub]
  change ‖x-c‖/(‖x‖*‖c‖) ≤ r/(L*(L-r))
  have hden : L*(L-r) ≤ ‖x‖*‖c‖ := by
    rw [mul_comm L]
    exact mul_le_mul hxp hl (by linarith) (norm_nonneg _)
  have hden0 : 0<L*(L-r) := mul_pos (by linarith) (by linarith)
  exact (div_le_div_of_nonneg_right hx (by positivity)).trans
    (div_le_div_of_nonneg_left hr hden0 hden)

theorem div_contains {a b : ComplexBall} {x y : ℂ} (hx : a.Contains x) (hy : b.Contains y)
    (h : b.apart) : (div a b).Contains (x/y) := by
  rw [div_eq_mul_inv]
  exact mul_contains hx (inv_contains hy h)

theorem real_bounds {a : ComplexBall} {x : ℂ} (hx : a.Contains x) :
    (a.realLower:ℝ) ≤ x.re ∧ x.re ≤ (a.realUpper:ℝ) := by
  have h := (Complex.abs_re_le_norm (x-toComplex a.center)).trans hx
  rw [Complex.sub_re,toComplex_re] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  simp only [realLower,realUpper,Rat.cast_add,Rat.cast_sub]
  constructor <;> linarith

end ComplexBall

/-- Derivative with respect to the second polynomial variable u. -/
def dy (p : Table) : Table :=
  p.map fun m => ⟨m.x,m.y-1,(m.y:QI)*m.c⟩

/-- A direct rational certificate of a complex ball on a root window,
including the exact error at its rounded center. -/
def Window.Bounds (v : Window) (p : Table) (b : ComplexBall) : Prop :=
  majorant (translated p v.center v.input - K b.center) v.radius v.width ≤ b.radius

theorem Window.bounds_sound (v : Window) {p : Table} {b : ComplexBall}
    (h : v.Bounds p b) {z u : ℂ}
    (hz : ‖z-toComplex v.center‖ ≤ (v.radius:ℝ))
    (hu : ‖u-toComplex v.input‖ ≤ (v.width:ℝ)) :
    b.Contains (eval toComplex z u p) := by
  have hr : 0≤v.radius := Rat.cast_nonneg.mp ((norm_nonneg _).trans hz)
  have hw : 0≤v.width := Rat.cast_nonneg.mp ((norm_nonneg _).trans hu)
  have hM := norm_eval_le_majorant (translated p v.center v.input-K b.center) hr hw hz hu
  simp only [eval_sub,eval_translated,eval_K,add_sub_cancel] at hM
  exact hM.trans ((Rat.cast_le (K:=ℝ)).mpr h)

end SingleResidueQuartic.Finite24
