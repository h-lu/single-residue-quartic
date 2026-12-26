module

public import SingleResidueQuartic.LowerDiskTransfer
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Contour.Residue.Quotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The complex energy fiber and its physical one-form

The normalized coordinate is a global parametrization of the affine
fiber away from ζ=0. We check the physical Jacobian V, not just
simplicity in the auxiliary cleared coordinate. The pullback of
T dZ/S is exactly r A_η/B_η, including the differential factor r.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open Set Filter MvPolynomial
open scoped Topology Polynomial

/-- The unit circle maps to an oval of real points for a real radius. -/
theorem fiberPoint_real (b : ℕ) (r : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    fiberPoint b (r : ℂ) z = (↑(r*z.re), ↑((r*z.re)^b+r*z.im)) := by
  have hx : flatX (r : ℂ) z = (↑(r*z.re) : ℂ) := by
    unfold flatX
    rw [Complex.inv_eq_conj hz]
    push_cast
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  have hv : flatV (r : ℂ) z = (↑(r*z.im) : ℂ) := by
    unfold flatV
    rw [Complex.inv_eq_conj hz]
    push_cast
    apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]
    ring
  simp [fiberPoint, hx, hv]

/-- Every affine point of the nonzero-energy complex fiber has a unique
nonzero normalized coordinate. In particular ζ=0 is not a physical point. -/
theorem fiberPoint_inverse (b : ℕ) {r : ℂ} (hr : r ≠ 0) {q : Plane}
    (hq : evalPlane (shearedEnergy b) q = r^2) :
    let z := evalPlane (shearedCoordinate b) q / r
    z ≠ 0 ∧ fiberPoint b r z = q := by
  rcases q with ⟨x,y⟩
  rw [eval_energy] at hq
  dsimp only
  rw [eval_coordinate]
  let Z := x+Complex.I*(y-x^b)
  let W := x-Complex.I*(y-x^b)
  have hZW : Z*W=r^2 := by
    dsimp [Z,W]
    linear_combination hq - Complex.I_sq*(y-x^b)^2
  have hZ : Z ≠ 0 := by
    intro h
    rw [h, zero_mul] at hZW
    exact (pow_ne_zero _ hr) hZW.symm
  change Z/r ≠ 0 ∧ fiberPoint b r (Z/r) = (x,y)
  refine ⟨div_ne_zero hZ hr, ?_⟩
  have h1 : r*(Z/r)=Z := by field_simp
  have h2 : r*(Z/r)⁻¹=W := by
    apply (mul_left_cancel₀ hZ)
    rw [hZW]
    field_simp
  have hx : flatX r (Z/r)=x := by
    unfold flatX
    rw [mul_add,h1,h2]
    dsimp [Z,W]
    ring
  have hv : flatV r (Z/r)=y-x^b := by
    unfold flatV
    rw [mul_sub,h1,h2]
    dsimp [Z,W]
    field_simp
    ring
  simp [fiberPoint,hx,hv]

theorem fiberPoint_injective (b : ℕ) {r z w : ℂ} (hr : r ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (h : fiberPoint b r z = fiberPoint b r w) : z = w := by
  apply mul_left_cancel₀ hr
  rw [← (fiberPoint_coordinates b r hz).2, ← (fiberPoint_coordinates b r hw).2,h]

/-- The complete real energy oval is the image of the normalized unit circle. -/
theorem realOval_param (b : ℕ) {r : ℝ} (hr : 0 < r) {x y : ℝ}
    (h : x^2+(y-x^b)^2=r^2) :
    ∃ z : ℂ, ‖z‖=1 ∧ fiberPoint b (r : ℂ) z = ((x : ℂ),(y : ℂ)) := by
  have hc : evalPlane (shearedEnergy b) ((x : ℂ),(y : ℂ)) = (r : ℂ)^2 := by
    rw [eval_energy]
    exact_mod_cast h
  let z := evalPlane (shearedCoordinate b) ((x : ℂ),(y : ℂ)) / (r : ℂ)
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨_,he⟩ := fiberPoint_inverse b hr' hc
  refine ⟨z, ?_, he⟩
  have hnorm : ‖evalPlane (shearedCoordinate b) ((x : ℂ),(y : ℂ))‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    rw [← Complex.normSq_eq_norm_sq, eval_coordinate, Complex.normSq_apply]
    have hpR : ((x:ℂ)^b).re = x^b := (congrArg Complex.re (Complex.ofReal_pow x b)).symm
    have hpI : ((x:ℂ)^b).im = 0 := (congrArg Complex.im (Complex.ofReal_pow x b)).symm
    simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, hpR, hpI, pow_two] using h
  change ‖evalPlane (shearedCoordinate b) ((x : ℂ),(y : ℂ)) / (r : ℂ)‖=1
  rw [norm_div, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne']

/-- Analyticity of the parametrization on the punctured coordinate plane. -/
theorem analyticAt_fiberPoint (b : ℕ) (r : ℂ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (fiberPoint b r) z := by
  have hx : AnalyticAt ℂ (flatX r) z := by
    unfold flatX
    exact (analyticAt_const.mul (analyticAt_id.add (analyticAt_id.inv hz) )).div_const
  have hv : AnalyticAt ℂ (flatV r) z := by
    unfold flatV
    exact (analyticAt_const.mul (analyticAt_id.sub (analyticAt_id.inv hz))).div_const
  exact hx.prod ((hx.pow _).add hv)

private theorem derivative_flatX (r : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (flatX r) (2*flatV r z/(-2*Complex.I*z)) z := by
  have h := (hasDerivAt_id z).add ((hasDerivAt_id z).inv hz)
  apply ((h.const_mul r).div_const 2).congr_deriv
  unfold flatV
  simp only [id]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem derivative_flatV (r : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (flatV r) (-2*flatX r z/(-2*Complex.I*z)) z := by
  have h := (hasDerivAt_id z).sub ((hasDerivAt_id z).inv hz)
  apply ((h.const_mul r).div_const (2*Complex.I)).congr_deriv
  unfold flatX
  simp only [id]
  field_simp
  ring

private theorem energy_partials (b : ℕ) (x y : ℂ) :
    evalPlane (pderiv 0 (shearedEnergy b)) (x,y) =
      2*x-2*(b : ℂ)*x^(b-1)*(y-x^b) ∧
    evalPlane (pderiv 1 (shearedEnergy b)) (x,y) = 2*(y-x^b) := by
  have hx : planeCoordinates (x,y) 0 = x := by simpa [evalPlane] using evalPlane_X x y
  have hy : planeCoordinates (x,y) 1 = y := by simpa [evalPlane] using evalPlane_Y x y
  constructor <;> simp [shearedEnergy, shear, evalPlane, pderiv_X, hx, hy]
  ring

/-- The parametrization's derivative is the physical Hamiltonian tangent
divided by −2iζ. This also verifies that the tangent never vanishes. -/
theorem derivative_fiberPoint (b : ℕ) (r : ℂ) {z : ℂ} (hz : z ≠ 0) :
    let q := fiberPoint b r z
    HasDerivAt (fiberPoint b r)
      (evalPlane (pderiv 1 (shearedEnergy b)) q/(-2*Complex.I*z),
       -evalPlane (pderiv 0 (shearedEnergy b)) q/(-2*Complex.I*z)) z := by
  dsimp only
  obtain ⟨hX,hY⟩ := energy_partials b (flatX r z) (flatX r z^b+flatV r z)
  have dx := derivative_flatX r hz
  have dv := derivative_flatV r hz
  have d : HasDerivAt (fiberPoint b r)
      (2*flatV r z/(-2*Complex.I*z),
       (b : ℂ)*flatX r z^(b-1)*(2*flatV r z/(-2*Complex.I*z)) +
         -2*flatX r z/(-2*Complex.I*z)) z := dx.prodMk ((dx.pow b).add dv)
  apply d.congr_deriv
  rw [fiberPoint, hY, hX]
  simp only [add_sub_cancel_left]
  apply Prod.ext
  · rfl
  · dsimp only
    field_simp
    ring

/-- Chain rule for the physical partial derivatives along any analytic curve. -/
theorem hasDerivAt_evalPlane_curve (F : PlanePolynomial) {γ : ℂ → Plane} {z : ℂ} {v : Plane}
    (hγ : HasDerivAt γ v z) :
    HasDerivAt (fun w => evalPlane F (γ w))
      (evalPlane (pderiv 0 F) (γ z)*v.1 + evalPlane (pderiv 1 F) (γ z)*v.2) z := by
  let L := fderiv ℂ (evalPlane F) (γ z)
  have h := ((analyticAt_evalPlane F (γ z)).differentiableAt.hasFDerivAt.comp_hasDerivAt z hγ)
  change HasDerivAt (fun w => evalPlane F (γ w)) (L v) z at h
  apply h.congr_deriv
  have e : v = v.1 • ((1,0):Plane) + v.2 • ((0,1):Plane) := by ext <;> simp
  calc
    L v = L (v.1 • ((1,0):Plane) + v.2 • ((0,1):Plane)) := congrArg L e
    _ = _ := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change v.1 * partialX (evalPlane F) (γ z) + v.2 * partialY (evalPlane F) (γ z) = _
      rw [partialX_evalPlane, partialY_evalPlane]
      ring

/-- The complex fiber coordinate is regular everywhere on the affine
nonzero-energy fiber. -/
theorem fiberPoint_deriv_ne_zero (b : ℕ) {r z : ℂ} (hr : r ≠ 0) (hz : z ≠ 0) :
    deriv (fiberPoint b r) z ≠ 0 := by
  have hγ := (analyticAt_fiberPoint b r hz).differentiableAt.hasDerivAt
  have hZ := hasDerivAt_evalPlane_curve (shearedCoordinate b) hγ
  have heq : (fun w => evalPlane (shearedCoordinate b) (fiberPoint b r w)) =ᶠ[𝓝 z] fun w => r*w := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact (fiberPoint_coordinates b r hw).2
  have hd := (hZ.congr_of_eventuallyEq heq.symm).unique ((hasDerivAt_id z).const_mul r)
  intro hn
  simp [hn] at hd
  exact hr hd.symm

/-- The actual Jacobian determinant at a zero of the lifted denominator. -/
theorem transverse_of_cleared {b m : ℕ} (hb : 2 ≤ b) (p₀ p₁ : Polynomial ℂ)
    {r t η z : ℂ} (he : η ≠ 0) (hr : r^2=1+η*t) (hz : z ≠ 0)
    (hzero : (clearedAffine b m p₀ p₁ (r,t)).eval z=0) :
    let S := liftedAffine b m η p₀ p₁
    evalPlane S (fiberPoint b r z)=0 ∧
      evalPlane (polynomialDenominator S (shearedEnergy b)) (fiberPoint b r z) =
        -2*Complex.I*z/(z^m) * (clearedAffine b m p₀ p₁ (r,t)).derivative.eval z := by
  let S := liftedAffine b m η p₀ p₁
  let B := clearedAffine b m p₀ p₁ (r,t)
  let γ := fiberPoint b r
  have hB : B.eval z = z^m * evalPlane S (γ z) := eval_clearedAffine hb p₀ p₁ he hr hz
  have hs : evalPlane S (γ z)=0 :=
    (mul_eq_zero.mp (hB.symm.trans hzero)).resolve_left (pow_ne_zero _ hz)
  have hev : (fun w => B.eval w) =ᶠ[𝓝 z] fun w => w^m * evalPlane S (γ w) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact eval_clearedAffine hb p₀ p₁ he hr hw
  have hd := hasDerivAt_evalPlane_curve S (derivative_fiberPoint b r hz)
  have hm := ((hasDerivAt_pow m z).mul hd).congr_of_eventuallyEq hev
  refine ⟨hs, ?_⟩
  have eq := (B.hasDerivAt z).unique hm
  change B.derivative.eval z = _ at eq
  rw [hs, mul_zero, zero_add] at eq
  change evalPlane (polynomialDenominator S (shearedEnergy b)) (γ z) =
    -2*Complex.I*z/(z^m) * B.derivative.eval z
  rw [eq]
  unfold polynomialDenominator
  change eval (planeCoordinates (γ z)) (_-_) = _
  rw [map_sub, map_mul, map_mul]
  simp only [γ, evalPlane]
  field_simp
  ring

/-- On the punctured fiber the physical differential agrees with the
cleared quotient, with the differential factor r from dZ=r dζ. -/
theorem fiberPullback_lifted {b m : ℕ} (hb : 2 ≤ b) (a₀ a₁ b₀ b₁ : Polynomial ℂ)
    {r t η z : ℂ} (he : η ≠ 0) (hr : r^2=1+η*t) (hz : z ≠ 0) :
    let T := liftedAffine b m η a₀ a₁
    let S := liftedAffine b m η b₀ b₁
    fiberPullback (evalPlane (differentialCoefficient b T 0)) (evalPlane (differentialCoefficient b T 1))
      (evalPlane S) (fiberPoint b r) z =
      r * (clearedAffine b m a₀ a₁ (r,t)).eval z / (clearedAffine b m b₀ b₁ (r,t)).eval z := by
  let T := liftedAffine b m η a₀ a₁
  let S := liftedAffine b m η b₀ b₁
  let γ := fiberPoint b r
  change fiberPullback (evalPlane (differentialCoefficient b T 0)) (evalPlane (differentialCoefficient b T 1))
    (evalPlane S) γ z = _
  have hγ := (analyticAt_fiberPoint b r hz).differentiableAt.hasDerivAt
  have hZ := hasDerivAt_evalPlane_curve (shearedCoordinate b) hγ
  have heq : (fun w => evalPlane (shearedCoordinate b) (γ w)) =ᶠ[𝓝 z] fun w => r*w := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact (fiberPoint_coordinates b r hw).2
  have hd := (hZ.congr_of_eventuallyEq heq.symm).unique ((hasDerivAt_id z).const_mul r)
  simp only [mul_one] at hd
  unfold fiberPullback differentialCoefficient
  change (_ * _ + _ * _) / _ = _
  simp only [evalPlane, map_mul]
  change (evalPlane T (γ z)*evalPlane (pderiv 0 (shearedCoordinate b)) (γ z)*(deriv γ z).1 +
      evalPlane T (γ z)*evalPlane (pderiv 1 (shearedCoordinate b)) (γ z)*(deriv γ z).2) /
    evalPlane S (γ z) = _
  simp_rw [mul_assoc]
  rw [← mul_add, hd, eval_clearedAffine hb a₀ a₁ he hr hz, eval_clearedAffine hb b₀ b₁ he hr hz]
  rw [show r * (z^m * evalPlane T (γ z)) = z^m * (evalPlane T (γ z)*r) by ring]
  exact (mul_div_mul_left _ _ (pow_ne_zero m hz)).symm

end SingleResidueQuartic.Lower
