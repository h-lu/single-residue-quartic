module

public import SingleResidueQuartic.LowerReadout
public import SingleResidueQuartic.LowerPhysicalDegree

/-!
# The frozen circle construction, before the moving-oval lift

The count is for the residue of the concrete circle-coordinate differential,
with one rational radius and one rational complex phase on a compact interval.
The physical-degree adapter is separate: its input is a verified affine trace
lift, which has not yet been constructed here.
-/

@[expose] public noncomputable section

open Set Filter Polynomial
open scoped Topology

namespace SingleResidueQuartic.Lower

/-- The closed-circle mark expressed in `Z` coordinates. -/
def circleMarkedRoot (n : ℕ) (R : ℚ) (t : ℝ) : ℂ :=
  (markedPencilRoot n t - 2 * Complex.I) / (R : ℂ)

/-- The residue at the mark of the exact cartesian circle-coordinate quotient `A/B`. -/
def circleMarkedResidue (n N : ℕ) (R : ℚ) (t : ℝ) : ℂ :=
  TauCeti.Contour.residue
    (fun z => (circleNumerator n N R (t : ℂ)).eval z / (circleDenominator n R (t : ℂ)).eval z)
    (circleMarkedRoot n R t)

/-- The hypotheses on a stationary-circle mark in Proposition 3.2. The
uniqueness on the **closed** disk includes absence of boundary zeros. -/
structure CircleMarkProperties (n N : ℕ) (R : ℚ) (t : ℝ) : Prop where
  inside : ‖circleMarkedRoot n R t‖ < 1
  notCenter : circleMarkedRoot n R t ≠ 0
  zero : (circleDenominator n R (t : ℂ)).eval (circleMarkedRoot n R t) = 0
  simple : (circleDenominator n R (t : ℂ)).derivative.eval (circleMarkedRoot n R t) ≠ 0
  numerator_ne_zero : (circleNumerator n N R (t : ℂ)).eval (circleMarkedRoot n R t) ≠ 0
  unique : ∀ w : ℂ, ‖w‖ ≤ 1 → (circleDenominator n R (t : ℂ)).eval w = 0 → w = circleMarkedRoot n R t
  denominator_at_center : (circleDenominator n R (t : ℂ)).eval 0 ≠ 0
  residue : circleMarkedResidue n N R t = (markedPencilRoot n t)^N

theorem HeightBranch.circleMarkProperties {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) (N : ℕ)
    {R : ℚ} (hp : 0 < (R : ℝ)) (hr : (R : ℝ) < 2)
    (hR : ∀ y ∈ heightBand n, ‖B.point y - 2 * Complex.I‖ < (R : ℝ))
    {t : ℝ} (ht : t ∈ B.parameters) : CircleMarkProperties n N R t := by
  obtain ⟨y, hy, rfl⟩ := ht
  have eq := B.markedPencilRoot_parameter hn hy
  obtain ⟨hi, hc, hz, hs, hnum, hun, hden, hres⟩ := B.circle_root hn hy hp hr (hR y hy) N
  exact ⟨by simpa only [circleMarkedRoot, eq] using hi,
    by simpa only [circleMarkedRoot, eq] using hc,
    by simpa only [circleMarkedRoot, eq] using hz,
    by simpa only [circleMarkedRoot, eq] using hs,
    by simpa only [circleMarkedRoot, eq] using hnum,
    by simpa only [circleMarkedRoot, eq] using hun,
    hden, by simpa only [circleMarkedResidue, circleMarkedRoot, eq] using hres⟩

/-- One frozen pencil and circle, together with the indexed simple zeros of
its *actual* weighted residue in the interior of the compact `t` interval. -/
structure FrozenCircleWitness (n N : ℕ) where
  branch : HeightBranch n
  radius : ℚ
  phase : ℚ
  radius_pos : 0 < (radius : ℝ)
  radius_lt_two : (radius : ℝ) < 2
  marks : ∀ t ∈ branch.parameters, CircleMarkProperties n N radius t
  parameters : CrossingIndex n N → ℝ
  distinct : Function.Injective parameters
  simpleZeros : ∀ i, parameters i ∈ interior branch.parameters ∧
    (rationalPhase phase * circleMarkedResidue n N radius (parameters i)).re = 0 ∧
    deriv (fun t => (rationalPhase phase * circleMarkedResidue n N radius t).re) (parameters i) ≠ 0

/-- Equation (4.1) for the concrete, exact §4–5 circle-coordinate data. -/
theorem exists_frozen_circle_witness {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) :
    Nonempty (FrozenCircleWitness n N) := by
  obtain ⟨B⟩ := exists_heightBranch hn
  obtain ⟨R, hp, hr, hR⟩ := B.exists_enclosing_radius hn
  obtain ⟨q, y, hinj, hzeros⟩ := B.exists_simple_crossings hn N hN
  have marks (t : ℝ) (ht : t ∈ B.parameters) : CircleMarkProperties n N R t :=
    B.circleMarkProperties hn N hp hr hR ht
  refine ⟨⟨B, R, q, hp, hr, marks, B.parameter ∘ y, hinj, ?_⟩⟩
  intro i
  simp only [Function.comp_apply]
  obtain ⟨_, hi, he, hd⟩ := hzeros i
  have hm : CircleMarkProperties n N R (B.parameter (y i)) := marks _ (interior_subset hi)
  have hev : (fun t => (rationalPhase q * circleMarkedResidue n N R t).re) =ᶠ[𝓝 (B.parameter (y i))]
      fun t => (rationalPhase q * (markedPencilRoot n t)^N).re := by
    filter_upwards [isOpen_interior.mem_nhds hi] with t ht
    rw [(marks t (interior_subset ht)).residue]
  exact ⟨hi, by rw [hm.residue, he], by
    rw [hev.deriv_eq]
    exact hd⟩

/-- Exact quartic allocation. The index set has `L(D)` elements, and the
circle polynomials and the degree budget come from the same `n,N,m`. -/
theorem exists_quartic_circle_witness {D : ℕ} (hD : 28 ≤ D) :
    let b := D / 14
    let m := b ^ 2
    let n := m / 2
    ∃ W : FrozenCircleWitness n m,
      Fintype.card (CrossingIndex n m) = quarticCount D ∧
      ∀ t : ℂ, (circleDenominator n W.radius t).natDegree ≤ 2 * m ∧
        (circleNumerator n m W.radius t).natDegree < 2 * m := by
  dsimp only
  let b := D / 14
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hm : 4 ≤ b^2 := pow_le_pow_left' hb 2
  obtain ⟨W⟩ := exists_frozen_circle_witness (n := b^2 / 2) (N := b^2) (by omega) (by omega)
  refine ⟨W, ?_, circle_input_degrees b hb W.radius⟩
  simp [quarticCount]

end SingleResidueQuartic.Lower
