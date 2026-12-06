module

public import SingleResidueQuartic.PolynomialReturn
public import SingleResidueQuartic.ReturnDisplacement
public import SingleResidueQuartic.UpperBound

/-! The paper's upper-bound comparison for polynomial perturbations of
regular periodic reference orbits. The family thresholds are taken before
the right limsup; the suprema then range over exactly the same data. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Filter Set
open scoped Topology

/-- Return-geometric and residue data used in the upper-bound proof.
The period annulus is used through its regular reference orbits and its
analytic energy section. All perturbations are actual polynomial ODEs.
No perturbed orbit, analytic flight tube, or analytic return is an input. -/
structure ResidueReturnFamily (D : ℕ) where
  fieldX : ℝ → RealPlanePolynomial
  fieldY : ℝ → RealPlanePolynomial
  fieldX_degree : ∀ e, (fieldX e).totalDegree ≤ D
  fieldY_degree : ∀ e, (fieldY e).totalDegree ≤ D
  fieldX_analytic : ∀ m, AnalyticAt ℝ (fun e => (fieldX e).coeff m) 0
  fieldY_analytic : ∀ m, AnalyticAt ℝ (fun e => (fieldY e).coeff m) 0
  launch : ℝ → ℝ × ℝ
  sectionLabels : Set ℝ
  section_open : IsOpen sectionLabels
  launch_analytic : AnalyticOnNhd ℝ launch sectionLabels
  left : ℝ
  right : ℝ
  interval_pos : left < right
  J : Set ℝ
  J_open : IsOpen J
  J_connected : IsPreconnected J
  interval_subset : Icc left right ⊆ J
  J_section : J ⊆ sectionLabels
  P : PlanePolynomial
  Q : PlanePolynomial
  S : PlanePolynomial
  H : PlanePolynomial
  P_degree : P.totalDegree ≤ D
  Q_degree : Q.totalDegree ≤ D
  S_degree : S.totalDegree ≤ D
  H_degree : H.totalDegree ≤ D + 1
  H_real : conjugatePolynomial H = H
  launch_energy : ∀ h ∈ sectionLabels, polynomialEnergy H (launch h) = h
  orbit : ∀ h ∈ sectionLabels,
    ReferenceEnergyOrbit (polynomialField fieldX fieldY 0) (polynomialEnergy H) (launch h) h
  μ : ℂ
  μ_ne_zero : μ ≠ 0
  c : ℝ
  z : ℝ → Plane
  u : ℝ → ℝ
  z_analytic : AnalyticOnNhd ℝ z J
  u_analytic : AnalyticOnNhd ℝ u J
  u_pos : ∀ h ∈ J, 0 < u h
  mark : ∀ h ∈ J, evalPlane S (z h) = 0 ∧ evalPlane H (z h) = (h : ℂ) ∧
    evalPlane (polynomialDenominator S H) (z h) ≠ 0
  representation : EqOn (firstVariation (actualEnergyReturn (polynomialField fieldX fieldY)
    launch (launch '' sectionLabels) (polynomialEnergy H)))
    (fun h => u h * realResidueLevel (normalizedNumerator μ P Q H) (polynomialDenominator S H) c (z h)) J
  variation_ne_zero : ∃ h ∈ J, firstVariation (actualEnergyReturn (polynomialField fieldX fieldY)
    launch (launch '' sectionLabels) (polynomialEnergy H)) h ≠ 0

namespace ResidueReturnFamily

variable {D : ℕ} (F : ResidueReturnFamily D)

/-- The real compact interval, including its endpoints. -/
def interval : Set ℝ := Icc F.left F.right

def field : ℝ → (ℝ × ℝ) → ℝ × ℝ := polynomialField F.fieldX F.fieldY

def sectionSet : Set (ℝ × ℝ) := F.launch '' F.sectionLabels

/-- The actual first positive return, written in `(ε,h)` coordinates. -/
def ret : ℝ × ℝ → ℝ := actualEnergyReturn F.field F.launch F.sectionSet (polynomialEnergy F.H)

/-- The perturbation derivative at zero of the actual energy displacement. -/
def variation : ℝ → ℝ := firstVariation F.ret

/-- The genuine subclass. This is nonvanishing of the unnormalized residue
on the entire representation interval, not just at the selected zeros. -/
def Genuine : Prop := ∀ h ∈ F.J,
  evalPlane (polynomialNumerator F.P F.Q F.H) (F.z h) /
    evalPlane (polynomialDenominator F.S F.H) (F.z h) ≠ 0

theorem variation_analytic : AnalyticOnNhd ℝ F.variation F.J := by
  intro h hh
  exact ((F.u_analytic h hh).fun_mul
    (analyticAt_realResidueLevel (F.z_analytic h hh) (F.mark h hh).2.2)).congr
    ((F.representation.eventuallyEq_of_mem (F.J_open.mem_nhds hh)).symm)

theorem ret_germ_on_section (h : ℝ) (hh : h ∈ F.sectionLabels) : AnalyticAt ℝ F.ret (0, h) ∧
    (∀ᶠ p in 𝓝 (0, h), IsEnergyFirstReturn F.field F.launch F.sectionSet (polynomialEnergy F.H) p
      (F.ret p)) ∧ F.ret (0, h) = h := by
  obtain ⟨A⟩ := exists_polynomial_transverseEnergyFlight F.fieldX_degree F.fieldY_degree
    F.fieldX_analytic F.fieldY_analytic F.section_open hh (F.launch_analytic h hh)
    F.launch_energy (F.orbit h hh)
  exact A.actualReturn_germ (polynomialField_contDiff F.fieldX F.fieldY)

theorem ret_germ (h : ℝ) (hh : h ∈ F.interval) : AnalyticAt ℝ F.ret (0, h) ∧
    (∀ᶠ p in 𝓝 (0, h), IsEnergyFirstReturn F.field F.launch F.sectionSet (polynomialEnergy F.H) p
      (F.ret p)) ∧ F.ret (0, h) = h :=
  F.ret_germ_on_section h (F.J_section (F.interval_subset hh))

/-- The normalized germ still describes the actual first return. Its base
slice is the first variation, with no quotient by zero at `ε = 0`. -/
theorem normalizedReturn_germ (h : ℝ) (hh : h ∈ F.sectionLabels) :
    AnalyticAt ℝ (normalizedReturnDisplacement F.ret) (0, h) ∧
      normalizedReturnDisplacement F.ret (0, h) = F.variation h ∧
      ∀ᶠ p in 𝓝 ((0 : ℝ), h), IsEnergyFirstReturn F.field F.launch F.sectionSet
        (polynomialEnergy F.H) p (p.2 + p.1 * normalizedReturnDisplacement F.ret p) := by
  obtain ⟨ha, hactual, _⟩ := F.ret_germ_on_section h hh
  refine ⟨analyticAt_normalizedReturnDisplacement ha, normalizedReturnDisplacement_zero _ _, ?_⟩
  filter_upwards [hactual, continuousAt_snd.tendsto.eventually (F.section_open.mem_nhds hh)] with p hp hmem
  have hret := return_eq_energy_add_mul_normalizedDisplacement (e := p.1)
    (F.ret_germ_on_section p.2 hmem).2.2
  exact (show F.ret p = p.2 + p.1 * normalizedReturnDisplacement F.ret p from hret) ▸ hp

/-- Uniform existence and the count for each sufficiently small **positive**
parameter of this family. In particular no fallback value of `ret` contributes. -/
theorem exists_small_actualReturn_count : ∃ δ : ℝ, 0 < δ ∧ ∀ e ∈ Ioo 0 δ,
    (∀ h ∈ F.interval, IsEnergyFirstReturn F.field F.launch F.sectionSet (polynomialEnergy F.H)
      (e, h) (F.ret (e, h))) ∧
    {h ∈ F.interval | F.ret (e, h) = h}.Finite ∧
    {h ∈ F.interval | F.ret (e, h) = h}.ncard ≤ zeroOrderCount F.variation F.interval := by
  obtain ⟨δ, hδ, hcount⟩ := exists_small_fixedPoint_count (ret := F.ret)
    F.interval_subset F.J_open F.J_connected F.variation_analytic F.variation_ne_zero
    (fun h hh => (F.ret_germ h hh).1) (fun h hh => (F.ret_germ h hh).2.2) (fun _ _ => rfl)
  have he : ∀ᶠ e : ℝ in 𝓝 0, ∀ h ∈ F.interval,
      IsEnergyFirstReturn F.field F.launch F.sectionSet (polynomialEnergy F.H) (e, h) (F.ret (e, h)) :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun h hh => (F.ret_germ h hh).2.1)
  obtain ⟨r, hr, hrdata⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min δ r, lt_min hδ hr, fun e he => ⟨hrdata ?_, hcount e ⟨he.1, he.2.trans_le (min_le_left _ _)⟩⟩⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he.1] using
    he.2.trans_le (min_le_right δ r)

theorem zeroOrders_le_four_degree_bound : {h ∈ F.interval | F.variation h = 0}.Finite ∧
    zeroOrderCount F.variation F.interval ≤ 4 * D ^ 3 * (D + 1) :=
  real_zeroOrder_sum_le_four_degree_bound F.H_real F.J_open F.J_connected F.z_analytic F.u_analytic
    F.u_pos F.mark F.representation F.variation_ne_zero F.interval F.interval_subset
    F.P_degree F.Q_degree F.S_degree F.H_degree

/-- The right limsup of distinct actual fixed points is bounded by the
first variation's zero order in the same family and on the same interval. -/
theorem fixedPointLimsup_le_variation :
    fixedPointLimsup F.ret F.interval ≤ (zeroOrderCount F.variation F.interval : ℕ∞) := by
  obtain ⟨δ, hδ, hcount⟩ := F.exists_small_actualReturn_count
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo 0 δ :=
    (show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and
      ((gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds)
  exact limsup_le_of_le isCobounded_le_of_bot
    (hsmall.mono fun e he => encard_le_coe_iff_finite_ncard_le.mpr (hcount e he).2)

end ResidueReturnFamily

/-- Supremum of the per-family right limsups (the order of operations in `C(D)`). -/
def fixedPointSup {D : ℕ} {ι : Type*} (F : ι → ResidueReturnFamily D) : ℕ∞ :=
  ⨆ i, fixedPointLimsup (F i).ret (F i).interval

/-- The sum of multiplicities is taken within each family before the
supremum (the order of operations in `Z(D)`). -/
def zeroOrderSup {D : ℕ} {ι : Type*} (F : ι → ResidueReturnFamily D) : ℕ∞ :=
  ⨆ i, (zeroOrderCount (F i).variation (F i).interval : ℕ∞)

/-- The comparison is for the very same index class on both sides. Taking
the subtype with `Genuine` gives the genuine version; no such restriction
is necessary for the relaxed version. -/
theorem fixedPointSup_le_zeroOrderSup {D : ℕ} {ι : Type*} (F : ι → ResidueReturnFamily D) :
    fixedPointSup F ≤ zeroOrderSup F := by
  unfold fixedPointSup zeroOrderSup
  exact iSup_le fun i => (F i).fixedPointLimsup_le_variation.trans
    (le_iSup (fun j => (zeroOrderCount (F j).variation (F j).interval : ℕ∞)) i)

theorem zeroOrderSup_le_four_degree_bound {D : ℕ} {ι : Type*} (F : ι → ResidueReturnFamily D) :
    zeroOrderSup F ≤ ((4 * D ^ 3 * (D + 1) : ℕ) : ℕ∞) :=
  iSup_le fun i => Nat.cast_le.mpr (F i).zeroOrders_le_four_degree_bound.2

/-- `C ≤ Z ≤ 4D³(D+1)` on the relaxed formal data. The indexed version above
also applies to any further restriction of the data. -/
theorem relaxed_return_supremum_bounds (D : ℕ) :
    let F : ResidueReturnFamily D → ResidueReturnFamily D := id
    fixedPointSup F ≤ zeroOrderSup F ∧ zeroOrderSup F ≤ ((4 * D ^ 3 * (D + 1) : ℕ) : ℕ∞) :=
  ⟨fixedPointSup_le_zeroOrderSup _, zeroOrderSup_le_four_degree_bound _⟩

/-- `C ≤ Z ≤ 4D³(D+1)` on the genuine formal data, using exactly the same
nonvanishing-residue subtype for the two suprema. -/
theorem genuine_return_supremum_bounds (D : ℕ) :
    let F := fun x : {F : ResidueReturnFamily D // F.Genuine} => x.val
    fixedPointSup F ≤ zeroOrderSup F ∧ zeroOrderSup F ≤ ((4 * D ^ 3 * (D + 1) : ℕ) : ℕ∞) :=
  ⟨fixedPointSup_le_zeroOrderSup _, zeroOrderSup_le_four_degree_bound _⟩

end SingleResidueQuartic
