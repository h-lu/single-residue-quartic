module

public import SingleResidueQuartic.Finite24Disk
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Certified finite root windows

The endpoint centers are dyadic approximations to the Newton centers of
the released check.py. Their origin is irrelevant for soundness: all
strict inequalities below are checked over ℚ in the Lean kernel. At the
middle we use the exact reference center −14i/15 instead of rounding a
Newton iterate, which also passes the whole-bracket radius 2⁻⁵⁰ test.
-/

@[expose] public section
namespace SingleResidueQuartic.Finite24

open Table Metric Set
open scoped Table Polynomial

def lowerMagnitude (q : QI) : ℚ := max |q.re| |q.im|

theorem lowerMagnitude_le_norm (q : QI) : (lowerMagnitude q : ℝ) ≤ ‖toComplex q‖ := by
  rw [lowerMagnitude, Rat.cast_max, max_le_iff]
  constructor
  · simpa using Complex.abs_re_le_norm (toComplex q)
  · simpa using Complex.abs_im_le_norm (toComplex q)

/-- Translate both variables with exact center coefficients. -/
def translated (p : Table) (c d : QI) : Table :=
  comp p (K c+Table.X) (K d+Table.Y)

theorem eval_translated (p : Table) (c d : QI) (z u : ℂ) :
    eval toComplex z u (translated p c d) =
      eval toComplex (toComplex c+z) (toComplex d+u) p := by
  simp [translated]

structure Window where
  center : QI
  input : QI
  radius : ℚ
  width : ℚ

def middleWindow : Window := ⟨zMidQ, 0, 1/2^50, widthQ⟩

def leftCenter : QI :=
  ⟨365097560466918735325733530473367/2^180,
    -1430329171474829601140688223705590651127144364320788928/2^180⟩

def rightCenter : QI :=
  ⟨-365097560466918735343052376867268/2^180,
    -1430329171474829601128226226974986491627730418168842104/2^180⟩

def leftWindow : Window := ⟨leftCenter, .C (-widthQ), 1/2^140, 0⟩
def rightWindow : Window := ⟨rightCenter, .C widthQ, 1/2^140, 0⟩

/-- The linear term of the centered polynomial at the central input. -/
def Window.linear (v : Window) : QI := evalQ (dx Bf) v.center v.input

/-- Total error in the shifted linear comparison, including input change
of the linear term when the bracket has positive width. -/
def Window.remainder (v : Window) : Table :=
  translated Bf v.center v.input - K v.linear * Table.X

def Window.Certified (v : Window) : Prop :=
  0 < v.radius ∧ 0 ≤ v.width ∧
  magnitude v.center+v.radius < 1 ∧ v.radius < lowerMagnitude v.center ∧
  0 < lowerMagnitude v.linear ∧
  majorant v.remainder v.radius v.width < lowerMagnitude v.linear*v.radius

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem middleWindow_certified : middleWindow.Certified := by
  unfold Window.Certified
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem leftWindow_certified : leftWindow.Certified := by
  unfold Window.Certified
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem rightWindow_certified : rightWindow.Certified := by
  unfold Window.Certified
  decide +kernel

/-- Every input covered by a certified window has one simple zero in
that disk. It is strictly interior to the unit disk and away from Z=0. -/
theorem Window.exists_root (v : Window) (hv : v.Certified) {u : ℂ}
    (hu : ‖u-toComplex v.input‖ ≤ (v.width:ℝ)) :
    ∃ z : ℂ, ‖z-toComplex v.center‖ < (v.radius:ℝ) ∧ ‖z‖<1 ∧ z≠0 ∧
      (atInput Bf u).eval z=0 ∧ (atInput Bf u).derivative.eval z≠0 ∧
      ∀ x : ℂ, ‖x-toComplex v.center‖ ≤ (v.radius:ℝ) →
        (atInput Bf u).eval x=0 → x=z := by
  rcases hv with ⟨hr,hw,hinside,hcenter,hlin,herr⟩
  let c := toComplex v.center
  let a := toComplex v.linear
  have hr' : 0 < (v.radius:ℝ) := Rat.cast_pos.mpr hr
  have ha : a ≠ 0 := by
    have h := lowerMagnitude_le_norm v.linear
    have h' : (0:ℝ)<(lowerMagnitude v.linear:ℝ) := Rat.cast_pos.mpr hlin
    exact norm_pos_iff.mp (h'.trans_le h)
  let P : Polynomial ℂ := Polynomial.C a*(Polynomial.X-Polynomial.C c)
  have hP (z : ℂ) : P.eval z = a*(z-c) := by simp [P]
  have hs : ∀ z ∈ sphere c (v.radius:ℝ), ‖P.eval z-(atInput Bf u).eval z‖ < ‖P.eval z‖ := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    rw [hP, eval_atInput, norm_sub_rev]
    have hM := norm_eval_le_majorant v.remainder hr.le hw
      (z := z-c) (u := u-toComplex v.input) hz.le hu
    have he : eval toComplex (z-c) (u-toComplex v.input) v.remainder =
        eval toComplex z u Bf-a*(z-c) := by
      simp only [Window.remainder, eval_sub, eval_translated, eval_mul, eval_K, eval_X]
      have h1 : toComplex v.center+(z-c)=z := by dsimp [c]; ring
      have h2 : toComplex v.input+(u-toComplex v.input)=u := by ring
      rw [h1,h2]
    rw [he] at hM
    have h' : (majorant v.remainder v.radius v.width:ℝ) <
        (lowerMagnitude v.linear:ℝ)*(v.radius:ℝ) := by
      simpa only [Rat.cast_mul] using (Rat.cast_lt (K := ℝ)).mpr herr
    rw [norm_mul,hz]
    exact hM.trans_lt (h'.trans_le
      (mul_le_mul_of_nonneg_right (lowerMagnitude_le_norm v.linear) hr'.le))
  obtain ⟨z,hz,h0,hd,hunique⟩ := polynomial_rouche_one
    (P := P) (Q := atInput Bf u) (c := c) (a := c) (r := (v.radius:ℝ))
    (by simpa only [mem_ball,dist_self] using hr')
    (by rw [hP,sub_self,mul_zero])
    (by simp [P,ha])
    (fun z _ hz => sub_eq_zero.mp ((mul_eq_zero.mp ((hP z).symm.trans hz)).resolve_left ha))
    hs
  have hzd : ‖z-c‖ < (v.radius:ℝ) := by simpa only [mem_ball,dist_eq_norm] using hz
  have hinside' : (magnitude v.center:ℝ)+(v.radius:ℝ)<1 := by
    simpa only [Rat.cast_add,Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr hinside
  have hcenter' : (v.radius:ℝ)<(lowerMagnitude v.center:ℝ) :=
    (Rat.cast_lt (K := ℝ)).mpr hcenter
  refine ⟨z,hzd,?_,?_,h0,hd,?_⟩
  · have htri := norm_le_insert' z c
    have hc := norm_toComplex_le v.center
    linarith
  · intro h
    rw [h,zero_sub,norm_neg] at hzd
    have hc := lowerMagnitude_le_norm v.center
    linarith
  · intro x hx hx0
    exact hunique x (by simpa only [mem_closedBall,dist_eq_norm] using hx) hx0

/-- Identify any of the three local certificates with the full physical
disk root; there is no choice between nearly coinciding branches. -/
theorem Window.encloses_physical_root (v : Window) (hv : v.Certified) {u : ℝ}
    (hu : |u|≤(widthQ:ℝ)) (hinput : ‖(u:ℂ)-toComplex v.input‖≤(v.width:ℝ)) :
    ∃ z : ℂ, ‖z-toComplex v.center‖<(v.radius:ℝ) ∧ ‖z‖<radiusReal u ∧ z≠0 ∧
      (atInput Bf (u:ℂ)).eval z=0 ∧ (atInput Bf (u:ℂ)).derivative.eval z≠0 ∧
      ∀ x : ℂ, ‖x‖≤radiusReal u → (atInput Bf (u:ℂ)).eval x=0 → x=z := by
  obtain ⟨z,hz,hi,hc,h0,hd,_⟩ := v.exists_root hv hinput
  have hr := (radiusReal_bounds hu).1
  obtain ⟨p,_,_,_,_,hp⟩ := one_enclosed_root hu
  have he : z=p := hp z (hi.trans hr).le h0
  refine ⟨z,hz,hi.trans hr,hc,h0,hd,?_⟩
  rw [he]
  exact hp

theorem middle_root_enclosure {u : ℝ} (hu : |u|≤(widthQ:ℝ)) :
    ∃ z : ℂ, ‖z-zMid‖ < (1/2^50:ℝ) ∧ ‖z‖<radiusReal u ∧ z≠0 ∧
      (atInput Bf (u:ℂ)).eval z=0 ∧ (atInput Bf (u:ℂ)).derivative.eval z≠0 ∧
      ∀ x : ℂ, ‖x‖≤radiusReal u → (atInput Bf (u:ℂ)).eval x=0 → x=z := by
  have h := middleWindow.encloses_physical_root middleWindow_certified hu
    (by simpa [middleWindow] using hu)
  simpa only [middleWindow,zMid,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one] using h

end SingleResidueQuartic.Finite24
