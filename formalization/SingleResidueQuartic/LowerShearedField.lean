module

public import SingleResidueQuartic.LowerFiber
public import SingleResidueQuartic.PolynomialReturn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The actual real polynomial field of §5

The vector field is exactly `(-G,E)` for the previously checked padded
one-form. In particular the two terms in the energy and angular rates
include the padding, with its original signs.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open Set Filter MvPolynomial
open scoped Topology ContDiff

/-- Embed a real phase point in the two complex physical coordinates. -/
def realPoint (q : ℝ × ℝ) : Plane := (↑q.1, ↑q.2)

def realPartPolynomial (F : PlanePolynomial) : RealPlanePolynomial :=
  AddMonoidAlgebra.map Complex.reCLM.toAddMonoidHom F

@[simp] theorem coeff_realPartPolynomial (F : PlanePolynomial) (d : Fin 2 →₀ ℕ) :
    (realPartPolynomial F).coeff d = (F.coeff d).re := rfl

theorem realPartPolynomial_degree (F : PlanePolynomial) :
    (realPartPolynomial F).totalDegree ≤ F.totalDegree := by
  unfold totalDegree
  apply Finset.sup_mono
  intro d hd
  simp only [mem_support_iff, coeff_realPartPolynomial] at hd ⊢
  exact fun h => hd (by rw [h]; simp)

theorem complexify_realPartPolynomial {F : PlanePolynomial} (h : conjugatePolynomial F = F) :
    MvPolynomial.map Complex.ofRealHom (realPartPolynomial F) = F := by
  ext d
  rw [MvPolynomial.coeff_map, coeff_realPartPolynomial]
  have he := congrArg (fun p : PlanePolynomial => p.coeff d) h
  simp only [conjugatePolynomial, MvPolynomial.coeff_map, starRingEnd_apply] at he
  apply Complex.ext
  · simp
  · have hh := congrArg Complex.im he
    simp at hh
    simp
    linarith

theorem totalDegree_realPartPolynomial_of_real {F : PlanePolynomial} (h : conjugatePolynomial F = F) :
    (realPartPolynomial F).totalDegree = F.totalDegree := by
  conv_rhs => rw [← complexify_realPartPolynomial h]
  unfold totalDegree
  rw [support_map_of_injective _ Complex.ofRealHom.injective]

theorem realPoint_coordinates (q : ℝ × ℝ) :
    planeCoordinates (realPoint q) = Complex.ofRealHom ∘ ![q.1,q.2] := by
  funext i
  fin_cases i
  · rfl
  · rfl

theorem eval_complexify (F : RealPlanePolynomial) (q : ℝ × ℝ) :
    evalPlane (MvPolynomial.map Complex.ofRealHom F) (realPoint q) = ↑(evalRealPlane F q) := by
  unfold evalPlane evalRealPlane
  rw [realPoint_coordinates]
  exact (map_eval Complex.ofRealHom ![q.1,q.2] F).symm

theorem evalRealPlane_realPart (F : PlanePolynomial) (q : ℝ × ℝ) :
    evalRealPlane (realPartPolynomial F) q = (evalPlane F (realPoint q)).re := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    have he : realPartPolynomial (C a) = C a.re := by ext d; simp [coeff_C, apply_ite Complex.re]
    rw [he]
    simp [evalRealPlane,evalPlane]
  | add p r hp hr =>
    have he : realPartPolynomial (p+r) = realPartPolynomial p+realPartPolynomial r := by
      ext d; simp [Complex.add_re]
    rw [he]
    simp only [evalRealPlane,evalPlane,map_add,Complex.add_re] at *
    rw [hp,hr]
  | mul_X p i hp =>
    have he : realPartPolynomial (p*X i) = realPartPolynomial p*X i := by
      ext d
      simp [coeff_mul_X', apply_ite Complex.re]
    rw [he]
    have hx : planeCoordinates (realPoint q) i = ( (![q.1,q.2] i : ℝ) : ℂ) := by
      rw [realPoint_coordinates]; rfl
    simp only [evalRealPlane,evalPlane,map_mul,eval_X,hx] at *
    rw [hp]
    simp [Complex.mul_re]

theorem conjugate_at_real (F : PlanePolynomial) (q : ℝ × ℝ) :
    evalPlane (conjugatePolynomial F) (realPoint q) = star (evalPlane F (realPoint q)) := by
  have h : star (realPoint q) = realPoint q := by ext <;> simp [realPoint]
  simpa only [h] using eval_conjugatePolynomial F (realPoint q)

theorem conjugate_involutive (F : PlanePolynomial) : conjugatePolynomial (conjugatePolynomial F) = F := by
  ext d
  simp only [conjugatePolynomial, MvPolynomial.coeff_map, starRingEnd_apply, star_star]

theorem conjugate_shearedEnergy (b : ℕ) :
    conjugatePolynomial (shearedEnergy b) = shearedEnergy b := by
  simp [conjugatePolynomial, shearedEnergy, shear]

theorem imaginaryPolynomial_real (F : PlanePolynomial) :
    conjugatePolynomial (imaginaryPolynomial F) = imaginaryPolynomial F := by
  unfold imaginaryPolynomial
  change MvPolynomial.map (starRingEnd ℂ) (_ * _) = _
  rw [map_mul, map_sub, map_C]
  have hc : (starRingEnd ℂ) (1 / (2 * Complex.I)) = 1 / (2 * -Complex.I) := by
    simp [map_ofNat]
  rw [hc]
  change C (1 / (2 * -Complex.I)) * (conjugatePolynomial F - conjugatePolynomial (conjugatePolynomial F)) =
    C (1 / (2 * Complex.I)) * (F - conjugatePolynomial F)
  rw [conjugate_involutive, mul_neg, div_neg, map_neg]
  ring

theorem baseCoefficient_real (b : ℕ) (S : PlanePolynomial) (i : Fin 2) :
    conjugatePolynomial (baseCoefficient b S i) = baseCoefficient b S i := by
  unfold baseCoefficient
  simp only [conjugatePolynomial, map_mul]
  change conjugatePolynomial S * conjugatePolynomial (conjugatePolynomial S) *
    MvPolynomial.map (starRingEnd ℂ) (pderiv i (shearedEnergy b)) = _
  rw [conjugate_involutive, ← pderiv_map]
  change _ * pderiv i (conjugatePolynomial (shearedEnergy b)) = _
  rw [conjugate_shearedEnergy]
  change conjugatePolynomial S * S * _ = S * conjugatePolynomial S * _
  ring

theorem paddedCoefficients_real (b D : ℕ) (μ : ℂ) (ε : ℝ) (T S : PlanePolynomial) :
    let F := paddedCoefficients b D μ (ε : ℂ) T S
    conjugatePolynomial F.1 = F.1 ∧ conjugatePolynomial F.2 = F.2 := by
  have hu (i : Fin 2) : conjugatePolynomial (unpaddedCoefficient b μ (ε : ℂ) T S i) =
      unpaddedCoefficient b μ (ε : ℂ) T S i := by
    unfold unpaddedCoefficient
    change MvPolynomial.map (starRingEnd ℂ) (_ - C (ε : ℂ) * _) = _
    rw [map_sub, map_mul, map_C]
    have he : (starRingEnd ℂ) (ε : ℂ) = (ε : ℂ) := by simp
    rw [he]
    change conjugatePolynomial (baseCoefficient b S i) -
      C (ε : ℂ) * conjugatePolynomial (perturbCoefficient b μ T S i) = _
    rw [baseCoefficient_real, perturbCoefficient, imaginaryPolynomial_real]
  constructor
  · change MvPolynomial.map (starRingEnd ℂ) (_+C ((ε : ℂ)^2)*X 0^D) = _
    simp only [map_add, map_mul, map_C, map_pow, MvPolynomial.map_X]
    have he : (starRingEnd ℂ) (ε : ℂ) = (ε : ℂ) := by simp
    rw [he]
    change conjugatePolynomial (unpaddedCoefficient b μ (ε : ℂ) T S 0) +
      (C (ε : ℂ))^2*X 0^D = unpaddedCoefficient b μ (ε : ℂ) T S 0 +
        C ((ε : ℂ)^2)*X 0^D
    rw [hu,map_pow]
  · exact hu 1

/-- Real polynomial components of exactly the frozen padded field. -/
def physicalFieldX (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (ε : ℝ) : RealPlanePolynomial :=
  -realPartPolynomial (paddedCoefficients b D μ (ε : ℂ) T S).2

def physicalFieldY (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (ε : ℝ) : RealPlanePolynomial :=
  realPartPolynomial (paddedCoefficients b D μ (ε : ℂ) T S).1

def physicalField (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) : ℝ → (ℝ × ℝ) → ℝ × ℝ :=
  polynomialField (physicalFieldX b D μ T S) (physicalFieldY b D μ T S)

theorem physicalField_degree {D : ℕ} (hD : 28 ≤ D) (μ : ℂ) {T S : PlanePolynomial}
    (ht : T.totalDegree ≤ 6 * (D/14)) (hs : S.totalDegree ≤ 6 * (D/14)) (ε : ℝ) :
    (physicalFieldX (D/14) D μ T S ε).totalDegree ≤ D ∧
    (physicalFieldY (D/14) D μ T S ε).totalDegree ≤ D ∧
    (ε ≠ 0 → (physicalFieldY (D/14) D μ T S ε).totalDegree = D) := by
  have hr := paddedCoefficients_real (D/14) D μ ε T S
  have hb : 2 ≤ D/14 := by omega
  simp only [physicalFieldX, physicalFieldY, totalDegree_neg,
    totalDegree_realPartPolynomial_of_real hr.1, totalDegree_realPartPolynomial_of_real hr.2]
  have hcap (i : Fin 2) := unpaddedCoefficient_degree hb μ (ε : ℂ) ht hs i
  by_cases he : ε = 0
  · subst ε
    simp only [paddedCoefficients, Complex.ofReal_zero, zero_pow (by decide : (2:ℕ) ≠ 0), C_0,
      zero_mul, add_zero]
    exact ⟨(hcap 1).trans (by omega), (hcap 0).trans (by omega), by simp⟩
  · have hp := paddedCoefficients_degree hD μ (ε : ℂ) (by exact_mod_cast he) ht hs
    exact ⟨hp.2.le, hp.1.le, fun _ => hp.1⟩

theorem physicalField_coeff_analytic (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (d : Fin 2 →₀ ℕ) :
    AnalyticAt ℝ (fun e => (physicalFieldX b D μ T S e).coeff d) 0 ∧
    AnalyticAt ℝ (fun e => (physicalFieldY b D μ T S e).coeff d) 0 := by
  simp only [physicalFieldX, physicalFieldY, coeff_neg, coeff_realPartPolynomial,
    paddedCoefficients, unpaddedCoefficient, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sub, coeff_C_mul, Complex.add_re,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← Complex.ofReal_pow, neg_sub]
  constructor
  · fun_prop
  · fun_prop

/-- Flat vertical coordinate and its horizontal derivative contribution. -/
def flatVReal (b : ℕ) (q : ℝ × ℝ) : ℝ := q.2 - q.1^b

def shearSlope (b : ℕ) (q : ℝ × ℝ) : ℝ := (b : ℝ)*q.1^(b-1)

def realEnergy (b : ℕ) (q : ℝ × ℝ) : ℝ := q.1^2+(flatVReal b q)^2

def realCoordinate (b : ℕ) (q : ℝ × ℝ) : ℂ := ⟨q.1, flatVReal b q⟩

theorem realEnergy_eq (b : ℕ) :
    polynomialEnergy (shearedEnergy b) = realEnergy b := by
  funext q
  unfold polynomialEnergy realEnergy flatVReal
  rw [← show realPoint q = ((q.1:ℂ),(q.2:ℂ)) from rfl, realPoint, eval_energy]
  norm_cast

theorem realCoordinate_eq (b : ℕ) (q : ℝ × ℝ) :
    evalPlane (shearedCoordinate b) (realPoint q) = realCoordinate b q := by
  unfold realPoint
  rw [eval_coordinate]
  apply Complex.ext <;> simp [realCoordinate,flatVReal,Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow]

/-- The global shear followed by the usual real-plane to complex-plane chart. -/
def shearChart (b : ℕ) : (ℝ × ℝ) ≃ₜ ℂ where
  toFun := realCoordinate b
  invFun z := (z.re, z.re^b+z.im)
  left_inv q := by simp [realCoordinate,flatVReal]
  right_inv z := by apply Complex.ext <;> simp [realCoordinate,flatVReal]
  continuous_toFun := by
    change Continuous (fun q : ℝ × ℝ => Complex.equivRealProdCLM.symm (q.1,flatVReal b q))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk (by unfold flatVReal; fun_prop))
  continuous_invFun := by fun_prop

@[simp] theorem realCoordinate_normSq (b : ℕ) (q : ℝ × ℝ) :
    Complex.normSq (realCoordinate b q) = realEnergy b q := by
  simp [Complex.normSq_apply,realEnergy,realCoordinate,pow_two]

def evalPhysical (F : PlanePolynomial) (q : ℝ × ℝ) : ℂ := evalPlane F (realPoint q)

theorem analyticAt_evalPhysical (F : PlanePolynomial) (q : ℝ × ℝ) : AnalyticAt ℝ (evalPhysical F) q := by
  exact ((analyticAt_evalPlane F (realPoint q)).restrictScalars (𝕜 := ℝ)).comp
    ((Complex.ofRealCLM.analyticAt _).comp analyticAt_fst |>.prod
      ((Complex.ofRealCLM.analyticAt _).comp analyticAt_snd))

theorem continuous_evalPhysical (F : PlanePolynomial) : Continuous (evalPhysical F) :=
  continuous_iff_continuousAt.mpr fun q => (analyticAt_evalPhysical F q).continuousAt

def speedFactor (S : PlanePolynomial) (q : ℝ × ℝ) : ℝ := Complex.normSq (evalPhysical S q)

def weightedProduct (μ : ℂ) (T S : PlanePolynomial) (q : ℝ × ℝ) : ℂ :=
  μ * evalPhysical T q * star (evalPhysical S q)

theorem energy_partials_real (b : ℕ) (q : ℝ × ℝ) :
    evalPhysical (pderiv 0 (shearedEnergy b)) q = ↑(2*q.1-2*shearSlope b q*flatVReal b q) ∧
    evalPhysical (pderiv 1 (shearedEnergy b)) q = ↑(2*flatVReal b q) := by
  unfold evalPhysical realPoint shearSlope flatVReal
  have hx : planeCoordinates ((q.1:ℂ),(q.2:ℂ)) 0 = q.1 := rfl
  have hy : planeCoordinates ((q.1:ℂ),(q.2:ℂ)) 1 = q.2 := rfl
  constructor <;> push_cast <;> simp [evalPlane,shearedEnergy,shear,pderiv_X,hx,hy] ; ring

theorem coordinate_partials_real (b : ℕ) (q : ℝ × ℝ) :
    evalPhysical (pderiv 0 (shearedCoordinate b)) q = 1-Complex.I*(shearSlope b q : ℂ) ∧
    evalPhysical (pderiv 1 (shearedCoordinate b)) q = Complex.I := by
  unfold evalPhysical realPoint shearSlope
  have hx : planeCoordinates ((q.1:ℂ),(q.2:ℂ)) 0 = q.1 := rfl
  have hy : planeCoordinates ((q.1:ℂ),(q.2:ℂ)) 1 = q.2 := rfl
  constructor <;> push_cast <;> simp [evalPlane,shearedCoordinate,shear,pderiv_X,hx] ; ring

theorem eval_imaginaryPolynomial (F : PlanePolynomial) (q : ℝ × ℝ) :
    evalPhysical (imaginaryPolynomial F) q = ↑(evalPhysical F q).im := by
  unfold evalPhysical imaginaryPolynomial
  rw [show evalPlane (C (1/(2*Complex.I))*(F-conjugatePolynomial F)) (realPoint q) =
    (1/(2*Complex.I))*(evalPlane F (realPoint q)-evalPlane (conjugatePolynomial F) (realPoint q)) by
      simp [evalPlane], conjugate_at_real]
  apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im] ; ring

/-- The actual field after differentiating the shear. These identities are
at arbitrary real phase points, not just at the unperturbed oval. -/
theorem physicalField_flat (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (e : ℝ) (q : ℝ × ℝ) :
    let F := physicalField b D μ T S e q
    let w := weightedProduct μ T S q
    F.1 = -2*speedFactor S q*flatVReal b q+e*w.re ∧
    F.2 - shearSlope b q*F.1 =
      2*speedFactor S q*q.1-e*w.im+e^2*q.1^D := by
  obtain ⟨h₀,h₁⟩ := energy_partials_real b q
  obtain ⟨z₀,z₁⟩ := coordinate_partials_real b q
  have eb (i : Fin 2) : evalPhysical (baseCoefficient b S i) q =
      (speedFactor S q : ℂ)*evalPhysical (pderiv i (shearedEnergy b)) q := by
    unfold evalPhysical baseCoefficient
    simp only [evalPlane,map_mul]
    change evalPlane S (realPoint q)*evalPlane (conjugatePolynomial S) (realPoint q)*_ = _
    rw [conjugate_at_real]
    unfold speedFactor evalPhysical
    change evalPlane S (realPoint q) * (starRingEnd ℂ) (evalPlane S (realPoint q)) * _ = _
    rw [Complex.mul_conj]
  have ep (i : Fin 2) : evalPhysical (perturbCoefficient b μ T S i) q =
      ↑(weightedProduct μ T S q * evalPhysical (pderiv i (shearedCoordinate b)) q).im := by
    rw [perturbCoefficient,eval_imaginaryPolynomial]
    unfold evalPhysical weightedProduct
    simp only [evalPlane,map_mul,eval_C]
    rw [show eval (planeCoordinates (realPoint q)) (conjugatePolynomial S) =
      star (evalPlane S (realPoint q)) from conjugate_at_real S q]
    rfl
  have eu (i : Fin 2) : evalPhysical (unpaddedCoefficient b μ (e : ℂ) T S i) q =
      evalPhysical (baseCoefficient b S i) q - (e : ℂ)*evalPhysical (perturbCoefficient b μ T S i) q := by
    simp [evalPhysical,unpaddedCoefficient,evalPlane]
  have ex : (physicalField b D μ T S e q).1 = -(evalPhysical (unpaddedCoefficient b μ (e : ℂ) T S 1) q).re := by
    unfold physicalField polynomialField physicalFieldX paddedCoefficients
    change eval ![q.1,q.2] (-realPartPolynomial _) = _
    rw [map_neg]
    exact congrArg Neg.neg (evalRealPlane_realPart _ q)
  have ey : (physicalField b D μ T S e q).2 =
      (evalPhysical (unpaddedCoefficient b μ (e : ℂ) T S 0) q).re + e^2*q.1^D := by
    unfold physicalField polynomialField physicalFieldY paddedCoefficients
    rw [evalRealPlane_realPart]
    have hx : planeCoordinates (realPoint q) 0 = (q.1 : ℂ) := rfl
    simp [evalPhysical,evalPlane,Complex.add_re,hx,← Complex.ofReal_pow]
  dsimp only
  rw [ex,ey,eu 0,eu 1,eb 0,eb 1,ep 0,ep 1,h₀,h₁,z₀,z₁]
  constructor <;> simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] <;> ring

/-- The energy derivative with the perturbation factor extracted exactly. -/
def energyRate (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (e : ℝ) (q : ℝ × ℝ) : ℝ :=
  2*((weightedProduct μ T S q * realCoordinate b q).re+e*q.1^D*flatVReal b q)

/-- The coefficient K of the physical one-form in (h,θ). -/
def angularK (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (e : ℝ) (q : ℝ × ℝ) : ℝ :=
  speedFactor S q-e*(weightedProduct μ T S q*realCoordinate b q).im/(2*realEnergy b q)
    +e^2*q.1^(D+1)/(2*realEnergy b q)

/-- Exact derivative of Z along a trajectory of the physical polynomial field. -/
def flatVelocity (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (e : ℝ) (q : ℝ × ℝ) : ℂ :=
  let F := physicalField b D μ T S e q
  ⟨F.1,F.2-shearSlope b q*F.1⟩

theorem hasDerivAt_realCoordinate {b : ℕ} {γ : ℝ → ℝ × ℝ} {t : ℝ} {v : ℝ × ℝ}
    (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => realCoordinate b (γ s)) ⟨v.1,v.2-shearSlope b (γ t)*v.1⟩ t := by
  have hx : HasDerivAt (fun s => (γ s).1) v.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ
  have hy : HasDerivAt (fun s => (γ s).2) v.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ
  exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk hx (hy.sub (hx.pow b)))

theorem hasDerivAt_energy_of_field {b D : ℕ} {μ : ℂ} {T S : PlanePolynomial}
    {e t : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : HasDerivAt γ (physicalField b D μ T S e (γ t)) t) :
    HasDerivAt (fun s => realEnergy b (γ s)) (e*energyRate b D μ T S e (γ t)) t := by
  let q := γ t
  let F := physicalField b D μ T S e q
  have hx : HasDerivAt (fun s => (γ s).1) F.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ
  have hy : HasDerivAt (fun s => (γ s).2) F.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ
  have h := (hx.pow 2).add ((hy.sub (hx.pow b)).pow 2)
  change HasDerivAt (fun s => realEnergy b (γ s)) (e*energyRate b D μ T S e q) t
  apply h.congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.sub_apply, Pi.pow_apply]
  change 2*q.1*F.1+2*flatVReal b q*(F.2-shearSlope b q*F.1) = _
  obtain ⟨h₀,h₁⟩ := physicalField_flat b D μ T S e q
  rw [h₁,h₀]
  simp [energyRate,realCoordinate,Complex.mul_re]
  ring

/-- The logarithmic angular derivative is exactly 2K, including the
quadratic padding. It is the physical-time angular speed. -/
theorem angularVelocity_eq (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (e : ℝ) (q : ℝ × ℝ)
    (hq : 0 < realEnergy b q) :
    (flatVelocity b D μ T S e q / realCoordinate b q).im = 2*angularK b D μ T S e q := by
  rw [Complex.div_im, realCoordinate_normSq]
  unfold flatVelocity
  obtain ⟨h₀,h₁⟩ := physicalField_flat b D μ T S e q
  rw [← sub_div]
  change (((physicalField b D μ T S e q).2 - shearSlope b q*(physicalField b D μ T S e q).1)*q.1 - (physicalField b D μ T S e q).1*flatVReal b q)/realEnergy b q = _
  rw [h₁,h₀]
  simp only [angularK,Complex.mul_im,realCoordinate]
  field_simp [hq.ne']
  simp [realEnergy,pow_succ]
  ring

@[simp] theorem angularK_zero (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (q : ℝ × ℝ) :
    angularK b D μ T S 0 q = speedFactor S q := by simp [angularK]

theorem continuous_speedFactor (S : PlanePolynomial) : Continuous (speedFactor S) :=
  Complex.continuous_normSq.comp (continuous_evalPhysical S)

theorem continuous_energyRate (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => energyRate b D μ T S p.1 p.2) := by
  have hT := continuous_evalPhysical T
  have hS := continuous_evalPhysical S
  have hW : Continuous (weightedProduct μ T S) := by unfold weightedProduct; fun_prop
  have hz : Continuous (realCoordinate b) := by
    change Continuous (shearChart b : (ℝ × ℝ) → ℂ)
    exact (shearChart b).continuous
  unfold energyRate flatVReal
  fun_prop

end SingleResidueQuartic.Lower
