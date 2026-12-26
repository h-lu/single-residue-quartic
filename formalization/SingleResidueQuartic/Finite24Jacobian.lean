module

public import SingleResidueQuartic.Finite24Root
import SingleResidueQuartic.LowerFiber
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Physical Jacobian identities with the unscaled fiber coordinate

These are identities on every nonpunctured complex fiber of the frozen
finite-η family, not just at an approximate numerical center.
-/

@[expose] public noncomputable section
namespace SingleResidueQuartic.Finite24

open SingleResidueQuartic.Lower
open MvPolynomial
open scoped Topology

private theorem X_form (h : ℂ) {z : ℂ} (hz : z ≠ 0) :
    unscaledX h z = (z+h*z⁻¹)/2 := by
  unfold unscaledX
  field_simp

private theorem V_form (h : ℂ) {z : ℂ} (hz : z ≠ 0) :
    unscaledV h z = (z-h*z⁻¹)/(2*Complex.I) := by
  unfold unscaledV
  field_simp

private theorem X_deriv (h : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (unscaledX h) (2*unscaledV h z/(-2*Complex.I*z)) z := by
  have hd := ((hasDerivAt_id z).add (((hasDerivAt_id z).inv hz).const_mul h)).div_const 2
  have hev : (fun v : ℂ => (v+h*v⁻¹)/2) =ᶠ[𝓝 z] unscaledX h := by
    filter_upwards [isOpen_ne.mem_nhds hz] with v hv
    exact (X_form h hv).symm
  apply (hd.congr_of_eventuallyEq hev.symm).congr_deriv
  unfold unscaledV
  simp only [id]
  field_simp
  linear_combination (z^2-h)*Complex.I_sq

private theorem V_deriv (h : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (unscaledV h) (-2*unscaledX h z/(-2*Complex.I*z)) z := by
  have hd := ((hasDerivAt_id z).sub (((hasDerivAt_id z).inv hz).const_mul h)).div_const (2*Complex.I)
  have hev : (fun v : ℂ => (v-h*v⁻¹)/(2*Complex.I)) =ᶠ[𝓝 z] unscaledV h := by
    filter_upwards [isOpen_ne.mem_nhds hz] with v hv
    exact (V_form h hv).symm
  apply (hd.congr_of_eventuallyEq hev.symm).congr_deriv
  unfold unscaledX
  simp only [id]
  field_simp
  ring

private theorem H_partials (x y : ℂ) :
    evalPlane (pderiv 0 (shearedEnergy 2)) (x,y) = 2*x-4*x*(y-x^2) ∧
      evalPlane (pderiv 1 (shearedEnergy 2)) (x,y) = 2*(y-x^2) := by
  have hx : planeCoordinates (x,y) 0 = x := by simpa [evalPlane] using evalPlane_X x y
  have hy : planeCoordinates (x,y) 1 = y := by simpa [evalPlane] using evalPlane_Y x y
  constructor <;> simp [shearedEnergy, shear, evalPlane, pderiv_X, hx, hy]
  ring

theorem point_derivative (h : ℂ) {z : ℂ} (hz : z ≠ 0) :
    let q := point h z
    HasDerivAt (point h)
      (evalPlane (pderiv 1 (shearedEnergy 2)) q/(-2*Complex.I*z),
       -evalPlane (pderiv 0 (shearedEnergy 2)) q/(-2*Complex.I*z)) z := by
  dsimp only
  obtain ⟨hx,hy⟩ := H_partials (unscaledX h z) (unscaledX h z^2+unscaledV h z)
  have dX := X_deriv h hz
  have dV := V_deriv h hz
  have d : HasDerivAt (point h)
      (2*unscaledV h z/(-2*Complex.I*z),
       2*unscaledX h z*(2*unscaledV h z/(-2*Complex.I*z))+
         -2*unscaledX h z/(-2*Complex.I*z)) z := by
    change HasDerivAt (fun x : ℂ => (unscaledX h x, unscaledX h x^2+unscaledV h x)) _ z
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, Pi.add_apply] using
      HasDerivAt.prodMk dX ((dX.pow 2).add dV)
  apply d.congr_deriv
  rw [point,hx,hy]
  simp only [add_sub_cancel_left]
  apply Prod.ext
  · rfl
  · dsimp only
    field_simp
    ring

def U : PlanePolynomial :=
  polynomialNumerator (differentialCoefficient 2 T 0) (differentialCoefficient 2 T 1)
    (shearedEnergy 2)

def V : PlanePolynomial := polynomialDenominator S (shearedEnergy 2)

private theorem coordinate_tangent (h : ℂ) {z : ℂ} (hz : z ≠ 0) :
    evalPlane (polynomialDenominator (shearedCoordinate 2) (shearedEnergy 2)) (point h z) =
      -2*Complex.I*z := by
  let q := point h z
  have hD := hasDerivAt_evalPlane_curve (shearedCoordinate 2) (point_derivative h hz)
  have he : (fun v => evalPlane (shearedCoordinate 2) (point h v)) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_ne.mem_nhds hz] with v hv
    exact (point_coordinates h hv).2
  have hd := (hD.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id z)
  dsimp only at hd
  unfold polynomialDenominator
  change eval (planeCoordinates q) (_-_) = _
  rw [map_sub,map_mul,map_mul]
  change evalPlane (pderiv 0 (shearedCoordinate 2)) q *
    evalPlane (pderiv 1 (shearedEnergy 2)) q -
    evalPlane (pderiv 1 (shearedCoordinate 2)) q *
      evalPlane (pderiv 0 (shearedEnergy 2)) q = _
  change _ * (_/(-2*Complex.I*z)) + _ * (-_/(-2*Complex.I*z)) = 1 at hd
  field_simp at hd
  dsimp [q]
  linear_combination -hd

theorem physical_U_identity (u : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z^6 * evalPlane U (point (energy u) z) =
      -2 * Complex.I * z * Table.eval toComplex z u Af := by
  rw [Af_exact u hz]
  let q := point (energy u) z
  have he : evalPlane U q = evalPlane T q *
      evalPlane (polynomialDenominator (shearedCoordinate 2) (shearedEnergy 2)) q := by
    unfold U polynomialNumerator differentialCoefficient polynomialDenominator
    change eval (planeCoordinates q) _ = eval (planeCoordinates q) _ * eval (planeCoordinates q) _
    simp only [map_sub,map_mul]
    ring
  rw [he, coordinate_tangent (energy u) hz]
  ring

theorem physical_V_identity (u : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z^6 * evalPlane V (point (energy u) z) =
      -2*Complex.I*(z*(atInput Bf u).derivative.eval z-6*(atInput Bf u).eval z) := by
  let q := point (energy u) z
  have hev : (fun w => (atInput Bf u).eval w) =ᶠ[𝓝 z]
      fun w => w^6*evalPlane S (point (energy u) w) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [eval_atInput]
    exact Bf_exact u hw
  have hd := hasDerivAt_evalPlane_curve S (point_derivative (energy u) hz)
  have hder := ((hasDerivAt_pow 6 z).mul hd).congr_of_eventuallyEq hev
  have heq := ((atInput Bf u).hasDerivAt z).unique hder
  change (atInput Bf u).derivative.eval z =
    6*z^5*evalPlane S q + z^6*(evalPlane (pderiv 0 S) q*
        (evalPlane (pderiv 1 (shearedEnergy 2)) q/(-2*Complex.I*z)) +
      evalPlane (pderiv 1 S) q*(-evalPlane (pderiv 0 (shearedEnergy 2)) q/(-2*Complex.I*z))) at heq
  rw [heq, eval_atInput, Bf_exact u hz]
  unfold V polynomialDenominator
  change z^6 * eval (planeCoordinates q) (_-_) = _
  rw [map_sub,map_mul,map_mul]
  change z^6 * (evalPlane (pderiv 0 S) q * evalPlane (pderiv 1 (shearedEnergy 2)) q -
      evalPlane (pderiv 1 S) q * evalPlane (pderiv 0 (shearedEnergy 2)) q) = _
  change _ = -2*Complex.I*(z*(6*z^5*evalPlane S q+_)-6*(z^6*evalPlane S q))
  field_simp
  ring

/-- Exactly the physical Jacobians, and their ratio, at an actual simple
cleared root; no residual normalization factor of sqrt(h) occurs. -/
theorem physical_Jacobians_at_root (u : ℂ) {z : ℂ} (hz : z≠0)
    (h0 : (atInput Bf u).eval z=0) (hd : (atInput Bf u).derivative.eval z≠0) :
    let q := point (energy u) z
    evalPlane S q=0 ∧ evalPlane V q≠0 ∧
      evalPlane U q/evalPlane V q = (atInput Af u).eval z/(atInput Bf u).derivative.eval z := by
  dsimp only
  have hb := Bf_exact u hz
  rw [eval_atInput] at h0
  have hs : evalPlane S (point (energy u) z)=0 :=
    (mul_eq_zero.mp (hb.symm.trans h0)).resolve_left (pow_ne_zero _ hz)
  have hv := physical_V_identity u hz
  rw [eval_atInput,h0,mul_zero,sub_zero] at hv
  have hn : -2*Complex.I*z*(atInput Bf u).derivative.eval z≠0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hz) hd
  have hv0 : evalPlane V (point (energy u) z)≠0 := by
    intro hV
    rw [hV,mul_zero] at hv
    apply hn
    rw [mul_assoc, ← hv]
  refine ⟨hs,hv0,?_⟩
  have hu := physical_U_identity u hz
  rw [← eval_atInput] at hu
  apply (div_eq_div_iff hv0 hd).mpr
  have he : z^6 * (evalPlane U (point (energy u) z) * (atInput Bf u).derivative.eval z) =
      z^6 * ((atInput Af u).eval z * evalPlane V (point (energy u) z)) := by
    calc
      _ = (-2*Complex.I*z*(atInput Af u).eval z)*(atInput Bf u).derivative.eval z := by rw [← hu]; ring
      _ = (atInput Af u).eval z*(-2*Complex.I*(z*(atInput Bf u).derivative.eval z)) := by ring
      _ = _ := by rw [← hv]; ring
  exact mul_left_cancel₀ (pow_ne_zero 6 hz) he

end SingleResidueQuartic.Finite24
