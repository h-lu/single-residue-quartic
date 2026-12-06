module

public import PlanarDynamics.PositiveClock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The finite, not necessarily periodic, version of the owner's positive
clock. Extend the speed by its two endpoint values before taking the
reciprocal integral. This gives a globally invertible clock while
preserving the exact speed on the entire prescribed interval. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Set Filter Function MeasureTheory
open scoped Topology Interval

structure PositiveIntervalClock (speed : ℝ → ℝ) (L : ℝ) where
  time : ℝ
  phase : ℝ ≃o ℝ
  time_pos : 0 < time
  phase_zero : phase 0 = 0
  phase_end : phase time = L
  phase_deriv : ∀ t ∈ Icc 0 time, HasDerivAt (fun t => phase t) (speed (phase t)) t

namespace PositiveIntervalClock

variable {speed : ℝ → ℝ} {L : ℝ} (C : PositiveIntervalClock speed L)

theorem phase_mem {t : ℝ} (ht : t ∈ Icc 0 C.time) : C.phase t ∈ Icc 0 L := by
  constructor
  · rw [← C.phase_zero]
    exact C.phase.monotone ht.1
  · exact (C.phase.monotone ht.2).trans (le_of_eq C.phase_end)

theorem phase_mem_open {t : ℝ} (ht : t ∈ Ioo 0 C.time) : C.phase t ∈ Ioo 0 L := by
  constructor
  · rw [← C.phase_zero]
    exact C.phase.strictMono ht.1
  · exact (C.phase.strictMono ht.2).trans_le (le_of_eq C.phase_end)

end PositiveIntervalClock

/-- Invert a positive continuous speed on a finite interval. No periodicity
and no pre-existing trajectory are required. -/
def positiveIntervalClock {speed : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hc : Continuous speed) (hp : ∀ θ ∈ Icc 0 L, 0 < speed θ) :
    PositiveIntervalClock speed L := by
  let g : ℝ → ℝ := fun x => (speed (projIcc 0 L hL.le x))⁻¹
  have hpos (x : ℝ) : 0 < g x := inv_pos.mpr (hp _ (projIcc 0 L hL.le x).2)
  have hg₀ : Continuous (fun x : ℝ => speed (projIcc 0 L hL.le x)) :=
    hc.comp (continuous_subtype_val.comp continuous_projIcc)
  have hg : Continuous g := hg₀.inv₀ (fun x => (hp _ (projIcc 0 L hL.le x).2).ne')
  let τ : ℝ → ℝ := fun θ => ∫ x in 0..θ, g x
  have hd (θ : ℝ) : HasDerivAt τ (g θ) θ := (hg.integral_hasStrictDerivAt 0 θ).hasDerivAt
  have hm : StrictMono τ := strictMono_of_deriv_pos fun θ => by rw [(hd θ).deriv]; exact hpos _
  have hzero : τ 0 = 0 := by simp [τ]
  have htime : 0 < τ L := hzero ▸ hm hL
  have hgleft {x : ℝ} (hx : x ≤ 0) : g x = (speed 0)⁻¹ := by
    dsimp [g]
    rw [projIcc_of_le_left hL.le hx]
  have hgright {x : ℝ} (hx : L ≤ x) : g x = (speed L)⁻¹ := by
    dsimp [g]
    rw [projIcc_of_right_le hL.le hx]
  have hleft {x : ℝ} (hx : x ≤ 0) : τ x = x*(speed 0)⁻¹ := by
    change (∫ s in 0..x, g s) = _
    have he : (∫ s in 0..x, g s) = ∫ _ in 0..x, (speed 0)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_ge hx] at hs
      exact hgleft hs.2
    rw [he]
    simp
  have hright {x : ℝ} (hx : L ≤ x) : τ x = τ L+(x-L)*(speed L)⁻¹ := by
    have he : (∫ s in L..x,g s) = ∫ _ in L..x, (speed L)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hx] at hs
      exact hgright hs.1
    change (∫ s in 0..x,g s) = (∫ s in 0..L,g s)+(x-L)*(speed L)⁻¹
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ:=volume) 0 L)
      (hg.intervalIntegrable (μ:=volume) L x),he]
    simp
  have hsurj : Surjective τ := by
    intro t
    have h0 := hp 0 ⟨le_rfl,hL.le⟩
    have h1 := hp L ⟨hL.le,le_rfl⟩
    by_cases ht : t ≤ 0
    · refine ⟨t*speed 0,?_⟩
      rw [hleft (mul_nonpos_of_nonpos_of_nonneg ht h0.le)]
      field_simp
    by_cases ht' : τ L ≤ t
    · refine ⟨L+(t-τ L)*speed L,?_⟩
      rw [hright (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht') h1.le))]
      field_simp
      ring
    · have hcont : ContinuousOn τ (Icc 0 L) :=
        (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
      obtain ⟨x,hx,hxt⟩ := intermediate_value_Icc hL.le hcont
        (show t∈Icc (τ 0) (τ L) by rw [hzero]; exact ⟨le_of_not_ge ht,le_of_not_ge ht'⟩)
      exact ⟨x,hxt⟩
  let e := hm.orderIsoOfSurjective τ hsurj
  have he (x : ℝ) : e x = τ x := rfl
  refine ⟨τ L,e.symm,htime,?_,?_,?_⟩
  · apply e.injective
    rw [e.apply_symm_apply,he,hzero]
  · apply e.injective
    rw [e.apply_symm_apply,he]
  · intro t ht
    have hmem : e.symm t ∈ Icc 0 L := by
      constructor
      · apply e.le_iff_le.mp
        rw [e.apply_symm_apply,he,hzero]
        exact ht.1
      · apply e.le_iff_le.mp
        rw [e.apply_symm_apply,he]
        exact ht.2
    have h := (hd (e.symm t)).of_local_left_inverse
      (g := (e.symm : ℝ → ℝ)) e.symm.continuous.continuousAt (hpos _).ne'
      (Eventually.of_forall fun x => e.apply_symm_apply x)
    simpa [g,projIcc_of_mem hL.le hmem] using h

end SingleResidueQuartic
