module

public import SingleResidueQuartic.LowerShearedField
public import PlanarDynamics.PositiveClock
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import SingleResidueQuartic.LowerMovingOval
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! The reference solution is the positively traversed sheared circle
with the physical time clock (not constant angular speed).
The owner's pinned positive-clock theorem supplies its global ODE solution
and the change of variables in the integral over a genuine full turn. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open Set Filter Function PlanarDynamics
open scoped Topology

def realLaunch (b : ℕ) (h : ℝ) : ℝ × ℝ := (Real.sqrt h,(Real.sqrt h)^b)

theorem analyticAt_realLaunch (b : ℕ) {h : ℝ} (hh : 0 < h) :
    AnalyticAt ℝ (realLaunch b) h := by
  have hlog : AnalyticAt ℝ Real.log h := analyticAt_log hh
  have he : AnalyticAt ℝ (fun x => Real.exp (Real.log x*(1/2))) h :=
    (hlog.mul analyticAt_const).rexp'
  have hs : AnalyticAt ℝ Real.sqrt h := by
    apply he.congr
    filter_upwards [lt_mem_nhds hh] with x hx
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  exact hs.prod (hs.pow b)

@[simp] theorem launch_flatV (b : ℕ) (h : ℝ) : flatVReal b (realLaunch b h) = 0 := by
  simp [flatVReal, realLaunch]

theorem launch_energy (b : ℕ) {h : ℝ} (hh : 0 ≤ h) : realEnergy b (realLaunch b h) = h := by
  simp [realEnergy,flatVReal,realLaunch,Real.sq_sqrt hh]

def anglePoint (b : ℕ) (h θ : ℝ) : ℝ × ℝ :=
  (Real.sqrt h*Real.cos θ,(Real.sqrt h*Real.cos θ)^b+Real.sqrt h*Real.sin θ)

@[simp] theorem anglePoint_zero (b : ℕ) (h : ℝ) :
    anglePoint b h 0 = realLaunch b h := by simp [anglePoint,realLaunch]

theorem anglePoint_periodic (b : ℕ) (h : ℝ) : Periodic (anglePoint b h) (2*Real.pi) := by
  intro θ
  simp [anglePoint,Real.cos_add_two_pi,Real.sin_add_two_pi]

@[simp] theorem anglePoint_flatV (b : ℕ) (h θ : ℝ) :
    flatVReal b (anglePoint b h θ) = Real.sqrt h*Real.sin θ := by
  simp [flatVReal,anglePoint]

theorem anglePoint_energy (b : ℕ) {h : ℝ} (hh : 0 ≤ h) (θ : ℝ) :
    realEnergy b (anglePoint b h θ) = h := by
  rw [realEnergy,anglePoint_flatV]
  change (Real.sqrt h*Real.cos θ)^2+(Real.sqrt h*Real.sin θ)^2=h
  rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,Real.sq_sqrt hh]

theorem anglePoint_coordinate (b : ℕ) (h θ : ℝ) :
    realCoordinate b (anglePoint b h θ) = circleMap 0 (Real.sqrt h) θ := by
  rw [circleMap_zero,Complex.exp_mul_I]
  apply Complex.ext <;>
    simp [realCoordinate,anglePoint,flatVReal,Complex.mul_re,Complex.mul_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re]

theorem continuous_anglePoint (b : ℕ) : Continuous (fun p : ℝ × ℝ => anglePoint b p.1 p.2) := by
  unfold anglePoint
  fun_prop

theorem anglePoint_no_early_return (b : ℕ) {h θ : ℝ} (hh : 0 < h) (ht : θ ∈ Ioo 0 (2*Real.pi)) :
    anglePoint b h θ ≠ realLaunch b h := by
  intro eq
  have hx : Real.sqrt h*Real.cos θ=Real.sqrt h := congrArg Prod.fst eq
  have hcos : Real.cos θ=1 := (mul_left_cancel₀ (Real.sqrt_pos.mpr hh).ne') (hx.trans (mul_one _).symm)
  exact ht.1.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos,ht.1]) ht.2).mp hcos)

def angleTangent (b : ℕ) (h θ : ℝ) : ℝ × ℝ :=
  let q := anglePoint b h θ
  (-flatVReal b q, q.1-shearSlope b q*flatVReal b q)

theorem hasDerivAt_anglePoint (b : ℕ) (h θ : ℝ) :
    HasDerivAt (anglePoint b h) (angleTangent b h θ) θ := by
  have hx := (Real.hasDerivAt_cos θ).const_mul (Real.sqrt h)
  have hv := (Real.hasDerivAt_sin θ).const_mul (Real.sqrt h)
  apply (HasDerivAt.prodMk hx ((hx.pow b).add hv)).congr_deriv
  rw [angleTangent,anglePoint_flatV]
  apply Prod.ext
  · simp
  · simp [anglePoint,shearSlope]
    ring

def turnSpeed (b : ℕ) (S : PlanePolynomial) (h θ : ℝ) : ℝ :=
  2*speedFactor S (anglePoint b h θ)

theorem turnSpeed_continuous (b : ℕ) (S : PlanePolynomial) (h : ℝ) :
    Continuous (turnSpeed b S h) := by
  have hA : Continuous (anglePoint b h) :=
    (continuous_anglePoint b).comp (continuous_const.prodMk continuous_id)
  exact continuous_const.mul ((continuous_speedFactor S).comp hA)

theorem turnSpeed_periodic (b : ℕ) (S : PlanePolynomial) (h : ℝ) :
    Periodic (turnSpeed b S h) (2*Real.pi) := by
  intro θ
  unfold turnSpeed
  rw [anglePoint_periodic]

theorem turnSpeed_pos {b : ℕ} {S : PlanePolynomial} {h : ℝ} (hh : 0 < h)
    (hs : ∀ q : ℝ × ℝ, realEnergy b q = h → evalPhysical S q ≠ 0) (θ : ℝ) :
    0 < turnSpeed b S h θ := by
  exact mul_pos (by norm_num) (Complex.normSq_pos.mpr (hs _ (anglePoint_energy b hh.le θ)))

theorem physicalField_angleTangent (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (h θ : ℝ) :
    turnSpeed b S h θ • angleTangent b h θ =
      physicalField b D μ T S 0 (anglePoint b h θ) := by
  let q := anglePoint b h θ
  obtain ⟨hx,hv⟩ := physicalField_flat b D μ T S 0 q
  simp only [zero_mul,add_zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hx hv
  change (2*speedFactor S q) • (-flatVReal b q,q.1-shearSlope b q*flatVReal b q) = _
  apply Prod.ext
  · change (2*speedFactor S q)*(-flatVReal b q) = (physicalField b D μ T S 0 q).1
    rw [hx]
    ring
  · simp only [Prod.smul_snd,smul_eq_mul]
    linarith [congrArg (fun s : ℝ => shearSlope b q*s) hx]

/-- One global, positive-time unperturbed solution, with its genuine first
period and its integral in angle. The same clock is used for both statements. -/
def referenceClock (b : ℕ) (S : PlanePolynomial) {h : ℝ} (hh : 0 < h)
    (hs : ∀ q : ℝ × ℝ, realEnergy b q = h → evalPhysical S q ≠ 0) :
    AngularClock (turnSpeed b S h) (2*Real.pi) :=
  angularClock Real.two_pi_pos (turnSpeed_continuous b S h)
    (turnSpeed_pos hh hs) (turnSpeed_periodic b S h)

def referenceOrbit (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) {h : ℝ} (hh : 0 < h)
    (hs : ∀ q : ℝ × ℝ, realEnergy b q = h → evalPhysical S q ≠ 0) :
    ReferenceEnergyOrbit (physicalField b D μ T S 0) (realEnergy b) (realLaunch b h) h := by
  let c := referenceClock b S hh hs
  let γ := fun t => anglePoint b h (c.phase t)
  have hsolves (t : ℝ) : HasDerivAt γ (physicalField b D μ T S 0 (γ t)) t := by
    exact physicalField_angleTangent b D μ T S h (c.phase t) ▸
      (hasDerivAt_anglePoint b h (c.phase t)).scomp t (c.phase_deriv t)
  refine ⟨c.period,γ,c.period_pos,hsolves,?_,?_,?_,?_,?_⟩
  · simp [γ,c.phase_zero]
  · change anglePoint b h (c.phase c.period) = _
    rw [c.phase_period,← zero_add (2*Real.pi),anglePoint_periodic,anglePoint_zero]
  · intro t _
    exact anglePoint_energy b hh.le _
  · intro t ht
    exact anglePoint_no_early_return b hh (c.phase_mem_first_turn ht)
  · intro hn
    obtain ⟨hx,hv⟩ := physicalField_flat b D μ T S 0 (realLaunch b h)
    rw [hn] at hv
    simp only [Prod.fst_zero,Prod.snd_zero,mul_zero,sub_zero,zero_mul,add_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0)] at hv
    have hp := Complex.normSq_pos.mpr (hs _ (launch_energy b hh.le))
    have hr := Real.sqrt_pos.mpr hh
    change 0=2*speedFactor S (realLaunch b h)*Real.sqrt h at hv
    exact (mul_pos (mul_pos (by norm_num) hp) hr).ne' hv.symm

/-- Physical time integrates the energy rate with the factor 2 from the
Hamiltonian speed cancelled, not an extra radius or energy factor. -/
theorem referenceOrbit_variation_integral (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) {h : ℝ}
    (hh : 0 < h) (hs : ∀ q : ℝ × ℝ, realEnergy b q = h → evalPhysical S q ≠ 0) :
    let O := referenceOrbit b D μ T S hh hs
    (∫ t in 0..O.period, energyRate b D μ T S 0 (O.path t)) =
      ∫ θ in 0..2*Real.pi,
        (μ*evalPhysical T (anglePoint b h θ)*realCoordinate b (anglePoint b h θ) /
          evalPhysical S (anglePoint b h θ)).re := by
  let c := referenceClock b S hh hs
  let a := anglePoint b h
  let g := fun θ => energyRate b D μ T S 0 (a θ)/turnSpeed b S h θ
  have hg : Continuous g := by
    have ha : Continuous a := (continuous_anglePoint b).comp (continuous_const.prodMk continuous_id)
    exact ((continuous_energyRate b D μ T S).comp (continuous_const.prodMk ha)).div
      (turnSpeed_continuous b S h) (fun θ => (turnSpeed_pos hh hs θ).ne')
  change (∫ t in 0..c.period, energyRate b D μ T S 0 (a (c.phase t))) = _
  calc
    _ = ∫ t in 0..c.period, turnSpeed b S h (c.phase t)*g (c.phase t) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [g]
      field_simp [(turnSpeed_pos hh hs (c.phase t)).ne']
    _ = ∫ θ in 0..2*Real.pi, g θ := c.integral_one_turn (turnSpeed_continuous b S h) g hg
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro θ _
      let q := a θ
      have hn := hs q (anglePoint_energy b hh.le θ)
      have hd : (speedFactor S q : ℂ) = evalPhysical S q * star (evalPhysical S q) :=
        (Complex.mul_conj _).symm
      have hdiv : weightedProduct μ T S q*realCoordinate b q/(speedFactor S q : ℂ) =
          μ*evalPhysical T q*realCoordinate b q/evalPhysical S q := by
        unfold weightedProduct
        rw [hd]
        have hc : star (evalPhysical S q) ≠ 0 := by
          intro h
          exact hn (star_eq_zero.mp h)
        field_simp [hn,hc]
      have hspos : 0 < speedFactor S q := Complex.normSq_pos.mpr hn
      change energyRate b D μ T S 0 q/(2*speedFactor S q) = _
      simp only [energyRate,zero_mul,add_zero]
      rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]
      change (weightedProduct μ T S q*realCoordinate b q).re/speedFactor S q =
        (μ*evalPhysical T q*realCoordinate b q/evalPhysical S q).re
      rw [← hdiv, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal,
        mul_zero, zero_div, add_zero]
      field_simp [hspos.ne']

end SingleResidueQuartic.Lower
