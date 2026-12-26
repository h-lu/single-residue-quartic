module

import SingleResidueQuartic

open SingleResidueQuartic Filter
open scoped Topology

noncomputable section

private abbrev xCoord : Plane →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ
private abbrev yCoord : Plane →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ ℂ ℂ

/-- On `X = h`, test both `dY/Y` and `Y dY/Y` at `Y = 0`.
Here the Jacobian has determinant `-1`, so sign matters for the first test. -/
example (h : ℂ) : ∃ γ : ℂ → Plane, γ 0 = (h, 0) ∧
    TauCeti.Contour.residue (fiberPullback (fun _ => 0) (fun _ => 1) yCoord γ) 0 = 1 ∧
    meromorphicOrderAt (fiberPullback (fun _ => 0) (fun _ => 1) yCoord γ) 0 = -1 ∧
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ fiberPullback (fun _ => 0) yCoord yCoord γ =ᶠ[𝓝[≠] 0] g := by
  have dx (p : Plane) : fderiv ℂ (⇑xCoord) p = xCoord := xCoord.hasFDerivAt.fderiv
  have dy (p : Plane) : fderiv ℂ (⇑yCoord) p = yCoord := yCoord.hasFDerivAt.fderiv
  have hV (p : Plane) : transverseDenominator yCoord xCoord p = -1 := by
    unfold transverseDenominator partialX partialY
    rw [dx p, dy p]
    simp
  have hVne (p : Plane) : transverseDenominator yCoord xCoord p ≠ 0 := by
    rw [hV p]
    simp
  obtain ⟨γ, hat, hγ, hγ', hcoords⟩ := exists_fiber_parameter
    (yCoord.analyticAt (h, 0)) (xCoord.analyticAt (h, 0)) rfl (hVne (h, 0))
  have hz : yCoord (γ 0) = 0 := by simp [hat]
  have hlevel : (xCoord ∘ γ) =ᶠ[𝓝 0] fun _ => xCoord (γ 0) := by
    filter_upwards [hcoords] with w hw
    simpa [Function.comp_apply, hat] using hw.2
  have hpole := marked_fiber_residue (P := fun _ => 0) (Q := fun _ => 1)
    hγ hγ' analyticAt_const analyticAt_const (yCoord.analyticAt _) (xCoord.analyticAt _)
    hz hlevel (hVne _)
  have hrem := marked_fiber_residue (P := fun _ => 0) (Q := yCoord)
    hγ hγ' analyticAt_const (yCoord.analyticAt _) (yCoord.analyticAt _) (xCoord.analyticAt _)
    hz hlevel (hVne _)
  have hU : tangentNumerator (fun _ => 0) (fun _ => 1) xCoord (γ 0) = -1 := by
    rw [tangentNumerator, zero_mul, one_mul, partialX, dx]
    simp
  have hU0 : tangentNumerator (fun _ => 0) yCoord xCoord (γ 0) = 0 := by
    rw [tangentNumerator, hz, zero_mul, zero_mul, sub_zero]
  have hUne : tangentNumerator (fun _ => 0) (fun _ => 1) xCoord (γ 0) ≠ 0 := by
    rw [hU]
    simp
  refine ⟨γ, hat, ?_, hpole.2.2.1 hUne, hrem.2.2.2 hU0⟩
  have hr := hpole.2.1
  rw [hU, hV] at hr
  simpa using hr
