module

import SingleResidueQuartic.Finite24Return
import Mathlib.Tactic.NormNum

open SingleResidueQuartic SingleResidueQuartic.Lower SingleResidueQuartic.Finite24
open Set Metric Filter Function ContinuousMap
open scoped Topology Interval

-- Exercise the general complex Picard construction on a nonzero field
-- with an explicitly integrable, nonconstant solution.
example :
    ∃ w : ℂ × ℂ → UnitPath ℂ,
      AnalyticOnNhd ℂ w (complexFlightDomain (1/8) (1/4)) ∧
      ∀ p ∈ complexFlightDomain (1/8) (1/4), ∀ t : Icc (0 : ℝ) 1,
        w p t=p.2+p.1*(t:ℝ) := by
  let θ : UnitPath ℂ := 0
  let F : ℂ × ℂ × ℂ → ℂ := fun _ => 1
  obtain ⟨w,hw,hsol⟩ := exists_quantitative_complexFlight
    (F:=F) (θ:=θ) (c:=1) (a:=1/8) (b:=1/4) (s:=1/2) (r:=1) (B:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun _ _ _ _ _ => analyticAt_const) (fun _ _ _ _ _ => by norm_num [F])
  refine ⟨w,hw,fun p hp t => ?_⟩
  have h := congrArg (fun z : UnitPath ℂ => z t) (hsol p hp).2.1
  have hG : complexPathField F θ (p,w p) = ContinuousMap.const _ (1:ℂ) := by
    ext s
    exact complexPathField_apply (fun _ => analyticAt_const) s
  rw [complexPicardStep] at h
  simp only [ContinuousMap.add_apply,ContinuousMap.const_apply,ContinuousMap.smul_apply,
    one_mul,hG,smul_eq_mul,complexUnitIntegral_apply] at h
  have he : UnitPath.extend (ContinuousMap.const (Icc (0:ℝ) 1) (1:ℂ)) = fun _ => 1 := rfl
  rw [he,intervalIntegral.integral_const] at h
  simpa using h.symm

-- The actual normalized displacement is holomorphic on the literal open
-- product disk, bounded by the paper's 2^130, with an exact endpoint identity.
example : AnalyticOnNhd ℂ normalizedDisplacement
    (ball (0:ℂ) (1/2^180) ×ˢ ball (0:ℂ) (1/2^33)) :=
  normalizedDisplacement_analytic

example {l u : ℂ} (hl : ‖l‖ < 1/2^180) (hu : ‖u‖ < 1/2^33) :
    angularSolution (l,u) 0=u ∧
      (∀ θ∈Icc (0:ℝ) (2*Real.pi),
        ‖angularSolution (l,u) θ‖ < (tubeQ:ℝ) ∧
        HasDerivWithinAt (angularSolution (l,u))
          (l*angularPhi l θ (angularSolution (l,u) θ)) (Icc 0 (2*Real.pi)) θ) ∧
      ‖normalizedDisplacement (l,u)‖ ≤ 2^130 ∧
      angularSolution (l,u) (2*Real.pi)=u+angleScale*l*normalizedDisplacement (l,u) := by
  have hp : (l,u)∈flowDomain := (flowDomain_iff _).mpr ⟨hl,hu⟩
  exact ⟨angularSolution_start hp,fun θ ht => ⟨angularSolution_in_tube hp θ,
    angularSolution_equation hp ht⟩,normalizedDisplacement_bound hp,angularSolution_endpoint hp⟩

example {u : ℝ} (hu : |u| ≤ (widthQ:ℝ)) :
    normalizedDisplacement (0,(u:ℂ)) = (realResidue u:ℂ) ∧
    |realDisplacement lambdaStar u-realResidue u| < (1/2^239:ℝ) ∧
    |deriv (realDisplacement lambdaStar) u-deriv realResidue u| < (1/2^205:ℝ) :=
  ⟨normalizedDisplacement_zero_complex hu,fixed_displacement_value_error_real hu,
    fixed_displacement_derivative_error_real hu⟩

-- Exact physical field at epsilon=2^-750, not a small-epsilon existential.
example : (etaQ:ℝ)*lambdaStar=(epsilonQ:ℝ) := perturbation_at_lambdaStar
example (q : ℝ × ℝ) :
    physicalField 2 24 1 T S (epsilonQ:ℝ) q =
      (evalRealPlane fieldX q,evalRealPlane fieldY q) := rfl

example {u : ℝ} (hu : |u| < initialRadius) :
    IsEnergyFirstReturn (physicalField 2 24 1 T S) (realLaunch 2)
      (realLaunch 2 '' Ioi 0) (realEnergy 2) ((epsilonQ:ℝ),hReal u)
      (hReal (angularInputReturn lambdaStar u)) := by
  have h := physical_firstReturn_of_angularFlow (real_fixed_parameters hu)
  simpa only [perturbation_at_lambdaStar] using h

-- The checked final object has a least period, is attracting under
-- genuine first returns, and is isolated among actual periodic images.
example :
    ∃ u : ℝ, |u| < (widthQ:ℝ) ∧ fixedEnergyReturn (hReal u)=hReal u ∧
      0 < deriv fixedEnergyReturn (hReal u) ∧ deriv fixedEnergyReturn (hReal u)<1 ∧
      (∀ v : ℝ, |v| ≤ (widthQ:ℝ) → fixedEnergyReturn (hReal v)=hReal v → v=u) ∧
      (∀ v : ℝ, |v| ≤ (widthQ:ℝ) →
        Tendsto (fun n : ℕ => fixedEnergyReturn^[n] (hReal v)) atTop (𝓝 (hReal u))) ∧
      ∃ τ : ℝ, ∃ γ : ℝ → ℝ × ℝ, 0<τ ∧
        IsIntegralCurve γ (fun _ => physicalField 2 24 1 T S (epsilonQ:ℝ)) ∧
        γ 0=realLaunch 2 (hReal u) ∧ (∃ t s, γ t≠γ s) ∧
        IsLeast {p : ℝ | 0<p ∧ Periodic γ p} τ ∧
        ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ⊆U ∧
          ∀ ψ : ℝ → ℝ × ℝ, ∀ p : ℝ, 0<p → Periodic ψ p →
            IsIntegralCurve ψ (fun _ => physicalField 2 24 1 T S (epsilonQ:ℝ)) →
            range ψ⊆U → range ψ=range γ := fixed24_isolated_attracting_cycle
