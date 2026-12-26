module

public import SingleResidueQuartic
public import SingleResidueQuartic.UpperSignChanges
public import SingleResidueQuartic.LowerPolynomialOval
public import SingleResidueQuartic.Finite24Return
import Mathlib.Tactic.NormNum
import all TauCeti.Analysis.Contour.Residue.Basic

/-!
# Proof exports for the single-residue statements

The public imports supply the original declarations. Two projections
below state consequences for the very same inputs, using the original
contour equalities and the physical coordinates of the finite certificate.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace SingleResidueQuartic.Lower.FrozenQuarticCycles

variable {D : ℕ} (C : FrozenQuarticCycles D)

/-- The actual variation along the selected open band, in contour form. -/
theorem physical_contour (hD : 28 ≤ D) {h : ℝ} (hh : h ∈ C.family.J) :
    C.family.variation h = (circleIntegral
      (fun z => C.family.μ * C.lift.clearedDifferential ((C.η : ℝ),(h-1)/(C.η : ℝ)) z) 0 1).im := by
  have hb : 2 ≤ D/14 := by omega
  have hdeg (e : ℝ) :
      (physicalFieldX (D/14) D (rationalPhase C.circle.phase) (C.lift.T C.η) (C.lift.S C.η) e).totalDegree ≤ D ∧
      (physicalFieldY (D/14) D (rationalPhase C.circle.phase) (C.lift.T C.η) (C.lift.S C.η) e).totalDegree ≤ D := by
    rw [← C.fieldX_eq, ← C.fieldY_eq]
    exact ⟨C.family.fieldX_degree e, C.family.fieldY_degree e⟩
  have hv := C.valid_mark h hh
  have hr : C.lift.physicalResidue C.η h = C.lift.residue ((C.η : ℝ),(h-1)/(C.η : ℝ)) :=
    hv.residue
  rw [ResidueReturnFamily.variation, C.return_eq, C.phase_eq.1,
    C.lift.actual_firstVariation_eq_residue hb D _ C.η_pos.ne' C.family.J_open
      (fun u hu => (C.valid_mark u hu).valid) hdeg hh,
    C.lift.circleIntegral_clearedDifferential _ hv.valid, hr]
  simp [Complex.mul_im, Complex.mul_re]

end SingleResidueQuartic.Lower.FrozenQuarticCycles

namespace SingleResidueQuartic.Finite24

open Function SingleResidueQuartic.Lower

/-- Read the literal lifted family on the physical energy bracket. -/
theorem physical_certificate :
    let T := liftedAffine 2 6 (etaQ : ℂ)
      (circleNumerator 2 9 R 0) (circleNumerator 2 9 R 1-circleNumerator 2 9 R 0)
    let S := liftedAffine 2 6 (etaQ : ℂ)
      (circleDenominator 2 R 0) (circleDenominator 2 R 1-circleDenominator 2 R 0)
    let fixedEnergyReturn := fun h : ℝ => shearedReturn 2 24 1 T S (Ioi 0) ((epsilonQ:ℝ),h)
    (physicalFieldX 2 24 1 T S (epsilonQ:ℝ)).totalDegree ≤ 23 ∧
    (physicalFieldY 2 24 1 T S (epsilonQ:ℝ)).totalDegree = 24 ∧
    (∀ v : ℝ, |v| ≤ (widthQ:ℝ) →
      IsEnergyFirstReturn (physicalField 2 24 1 T S) (realLaunch 2) (realLaunch 2 '' Ioi 0)
        (realEnergy 2) ((epsilonQ:ℝ),hReal v) (fixedEnergyReturn (hReal v))) ∧
    hReal (-(widthQ:ℝ)) < fixedEnergyReturn (hReal (-(widthQ:ℝ))) ∧
    fixedEnergyReturn (hReal (widthQ:ℝ)) < hReal (widthQ:ℝ) ∧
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
            range ψ⊆U → range ψ=range γ := by
  dsimp only
  rw [← T_exact, ← S_exact]
  have hw : 0 ≤ (widthQ : ℝ) := by norm_num [widthQ]
  have hscale : 0 < 2*Real.pi*lambdaStar := mul_pos Real.two_pi_pos lambdaStar_pos
  refine ⟨fixed_field_degree.1, fixed_field_degree.2, ?_, ?_, ?_,
    fixed24_isolated_attracting_cycle⟩
  · intro v hv
    have h := hv.trans_lt width_lt_initialRadius
    rw [actual_fixed_energy_return h]
    have hret := physical_firstReturn_of_angularFlow (real_fixed_parameters h)
    rwa [perturbation_at_lambdaStar] at hret
  · have h : |-(widthQ : ℝ)| < initialRadius := by
      rw [abs_neg, abs_of_nonneg hw]
      exact width_lt_initialRadius
    rw [actual_fixed_energy_return h, angularInputReturn_eq (real_fixed_parameters h)]
    exact hReal_strictMono (lt_add_of_pos_right _ (mul_pos hscale fixed_displacement_signs.1))
  · have h : |(widthQ : ℝ)| < initialRadius := by
      rw [abs_of_nonneg hw]
      exact width_lt_initialRadius
    rw [actual_fixed_energy_return h, angularInputReturn_eq (real_fixed_parameters h)]
    exact hReal_strictMono (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hscale fixed_displacement_signs.2))

end SingleResidueQuartic.Finite24

namespace SingleResidueQuartic

/- Right-hand side from Tau Ceti, Analysis/Contour/Residue/Basic.lean,
aa3cfad1274c06cff25f2b58848498b3c3f68d0f, lines 97–103.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Author Chris Birkbeck. Apache-2.0. Reindented for the equation. -/
/-- The full residue formula, including the default branch, for all inputs. -/
theorem residue_formula {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z₀ : ℂ) : TauCeti.Contour.residue f z₀ =
    haveI : Decidable (CompleteSpace E ∧ MeromorphicAt f z₀ ∧ meromorphicOrderAt f z₀ < 0) :=
      Classical.propDecidable _
    if h : CompleteSpace E ∧ MeromorphicAt f z₀ ∧ meromorphicOrderAt f z₀ < 0 then
      ((-1 - (meromorphicOrderAt f z₀).untop₀).toNat.factorial : ℂ)⁻¹ •
        iteratedDeriv (-1 - (meromorphicOrderAt f z₀).untop₀).toNat
          ((meromorphicOrderAt_ne_top_iff h.2.1).1 h.2.2.ne_top).choose z₀
    else 0 := by rfl

end SingleResidueQuartic
