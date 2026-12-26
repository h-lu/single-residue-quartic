module

public import SingleResidueQuartic.LowerMilestone
public import SingleResidueQuartic.LowerRationalLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The frozen quartic residue count on actual physical moving ovals

This assembles the R05 circle witness with the constructed trace lift.
The zeros counted here are simple zeros of the genuine physical
residue in the energy parameter. They are NOT asserted to be zeros
of a first-return variation or to be cycles of a polynomial field.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open Set Filter Metric Polynomial
open scoped Topology Polynomial

namespace OvalLift

variable {b m : ℕ} (L : OvalLift b m)

def weightedResidue (μ : ℂ) (p : ℝ × ℝ) : ℝ := (μ*L.residue p).re

theorem analyticAt_weightedResidue (μ : ℂ) {p : ℝ × ℝ} (h : L.Valid p) :
    AnalyticAt ℝ (L.weightedResidue μ) p :=
  (Complex.reCLM.analyticAt _).comp (analyticAt_const.mul (L.analyticAt_residue h))

/-- The actual residue on the energy fiber, read in its normalized
coordinate. Its definition uses the physical differential, not the
extended formula at η=0. -/
def physicalResidue (η h : ℝ) : ℂ :=
  TauCeti.Contour.residue (L.pullback (η,(h-1)/η)) (L.root (η,(h-1)/η))

def physicalMark (η h : ℝ) : Plane := L.mark (η,(h-1)/η)

private theorem energy_parameter_inverse {η t : ℝ} (he : η ≠ 0) :
    (1+η*t-1)/η=t := by field_simp; ring

theorem physicalMark_at_energy {η t : ℝ} (he : η ≠ 0) :
    L.physicalMark η (1+η*t) = L.mark (η,t) := by
  rw [physicalMark,energy_parameter_inverse he]

theorem analyticAt_physicalMark {η t : ℝ} (he : η ≠ 0) (h : L.Valid (η,t)) :
    AnalyticAt ℝ (L.physicalMark η) (1+η*t) := by
  have hp : AnalyticAt ℝ (fun h : ℝ => (η,(h-1)/η)) (1+η*t) :=
    analyticAt_const.prod ((analyticAt_id.sub analyticAt_const).div_const (c := η))
  have ht := L.analyticAt_mark h
  rw [← energy_parameter_inverse (t := t) he] at ht
  exact ht.comp (f := fun h : ℝ => (η,(h-1)/η)) hp

theorem physicalResidue_germ (hb : 2 ≤ b) {η t : ℝ} (he : η ≠ 0) (h : L.Valid (η,t)) :
    L.physicalResidue η =ᶠ[𝓝 (1+η*t)] fun h => L.residue (η,(h-1)/η) := by
  have hp : ContinuousAt (fun h : ℝ => (η,(h-1)/η)) (1+η*t) := by fun_prop
  have heq := energy_parameter_inverse (t := t) he
  have hc := hp.tendsto
  change Tendsto (fun h : ℝ => (η,(h-1)/η)) (𝓝 (1+η*t)) (𝓝 (η,(1+η*t-1)/η)) at hc
  rw [heq] at hc
  filter_upwards [hc.eventually (L.root_analytic_persist h).2] with u hu
  exact (L.physical_mark hb hu he).2.2.2.1

theorem physicalResidue_at_energy (hb : 2 ≤ b) {η t : ℝ} (he : η ≠ 0) (h : L.Valid (η,t)) :
    L.physicalResidue η (1+η*t) = L.residue (η,t) := by
  have hv := (L.physicalResidue_germ hb he h).self_of_nhds
  simpa only [energy_parameter_inverse he] using hv

theorem analyticAt_physicalResidue (hb : 2 ≤ b) {η t : ℝ} (he : η ≠ 0) (h : L.Valid (η,t)) :
    AnalyticAt ℝ (L.physicalResidue η) (1+η*t) := by
  have hp : AnalyticAt ℝ (fun h : ℝ => (η,(h-1)/η)) (1+η*t) :=
    analyticAt_const.prod ((analyticAt_id.sub analyticAt_const).div_const (c := η))
  have ht := L.analyticAt_residue h
  rw [← energy_parameter_inverse (t := t) he] at ht
  exact (ht.comp (f := fun h : ℝ => (η,(h-1)/η)) hp).congr (L.physicalResidue_germ hb he h).symm

/-- The derivative is in the physical energy, so the scale factor is 1/η.
This equality concerns the actual residue of the lifted differential. -/
theorem physicalReadout (hb : 2 ≤ b) (μ : ℂ) {η t : ℝ} (he : η ≠ 0) (h : L.Valid (η,t)) :
    (μ*L.physicalResidue η (1+η*t)).re = L.weightedResidue μ (η,t) ∧
      deriv (fun h => (μ*L.physicalResidue η h).re) (1+η*t) =
        deriv (fun t => L.weightedResidue μ (η,t)) t/η := by
  have hg := (L.physicalResidue_germ hb he h).mono fun u hu =>
    congrArg (fun z : ℂ => (μ*z).re) hu
  change (fun u => (μ*L.physicalResidue η u).re) =ᶠ[𝓝 (1+η*t)]
    fun u => L.weightedResidue μ (η,(u-1)/η) at hg
  have heq := energy_parameter_inverse (t := t) he
  have hv := hg.self_of_nhds
  change (μ*L.physicalResidue η (1+η*t)).re = L.weightedResidue μ (η,(1+η*t-1)/η) at hv
  rw [heq] at hv
  have hf : AnalyticAt ℝ (fun s => L.weightedResidue μ (η,s)) t :=
    (L.analyticAt_weightedResidue μ h).comp (f := fun s : ℝ => (η,s)) (analyticAt_const.prod analyticAt_id)
  have hd := hf.differentiableAt.hasDerivAt
  have hparam : HasDerivAt (fun u : ℝ => (u-1)/η) (1/η) (1+η*t) := by
    simpa using ((hasDerivAt_id (1+η*t)).sub_const 1).div_const η
  have hh : HasDerivAt (fun u => L.weightedResidue μ (η,(u-1)/η))
      (deriv (fun s => L.weightedResidue μ (η,s)) t*(1/η)) (1+η*t) := by
    have hd' : HasDerivAt (fun s => L.weightedResidue μ (η,s))
        (deriv (fun s => L.weightedResidue μ (η,s)) t) ((1+η*t-1)/η) := by rw [heq]; exact hd
    exact hd'.comp (1+η*t) hparam
  refine ⟨hv, ?_⟩
  rw [hg.deriv_eq,hh.deriv]
  ring

/-- All the physical conditions needed from §3 on a single energy fiber.
In addition to the actual residue, this records the genuine pole and
the absence of any additional denominator zero on the closed disk. -/
structure PhysicalOvalMark (p : ℝ × ℝ) : Prop where
  valid : L.Valid p
  energy : evalPlane (shearedEnergy b) (L.mark p) = (movingEnergy p : ℂ)
  zero : evalPlane (L.S p.1) (L.mark p) = 0
  transverse : evalPlane (polynomialDenominator (L.S p.1) (shearedEnergy b)) (L.mark p) ≠ 0
  residue : TauCeti.Contour.residue (L.pullback p) (L.root p) = L.residue p
  genuine : L.residue p ≠ 0
  regularCoordinate : deriv (fiberPoint b (↑(movingRadius p))) (L.root p) ≠ 0
  numerator_ne_zero : evalPlane (L.T p.1) (L.mark p) ≠ 0
  order : meromorphicOrderAt (L.pullback p) (L.root p) = -1
  center : ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ z ≠ 0, L.pullback p z = f z
  analyticElsewhere : ∀ z ≠ 0, ‖z‖ ≤ 1 → z ≠ L.root p → AnalyticAt ℂ (L.pullback p) z
  real_no_zero : ∀ x y : ℝ, x^2+(y-x^b)^2=movingEnergy p →
    evalPlane (L.S p.1) ((x : ℂ),(y : ℂ)) ≠ 0
  unique : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 →
    evalPlane (L.S p.1) (fiberPoint b ↑(movingRadius p) z) = 0 → z = L.root p
  analyticMark : AnalyticAt ℝ (L.physicalMark p.1) (movingEnergy p)
  analyticResidue : AnalyticAt ℝ (L.physicalResidue p.1) (movingEnergy p)

theorem physicalOvalMark (hb : 2 ≤ b) {p : ℝ × ℝ} (he : p.1 ≠ 0) (h : L.Valid p) :
    L.PhysicalOvalMark p := by
  obtain ⟨hE,hs,hV,hr,ho,hc⟩ := L.physical_mark hb h he
  obtain ⟨hreal,hunique⟩ := L.physical_separation hb h he
  have hreg := fiberPoint_deriv_ne_zero b (r := (movingRadius p : ℂ))
    (by exact_mod_cast (Real.sqrt_pos.mpr h.positive).ne') h.disk.notCenter
  have hnum : evalPlane (L.T p.1) (L.mark p) ≠ 0 := by
    intro hn
    apply h.disk.numerator_ne_zero
    rw [(L.eval_cleared hb he h.positive h.disk.notCenter).1]
    change _ * evalPlane (L.T p.1) (L.mark p) = _
    rw [hn,mul_zero]
  exact ⟨h,hE,hs,hV,hr,L.residue_ne_zero h,hreg,hnum,ho,hc,
    fun z hz hdisk hn => L.analyticAt_pullback_off_mark hb h he hz hdisk hn,hreal,hunique,
    L.analyticAt_physicalMark he h,L.analyticAt_physicalResidue hb he h⟩

/-- The reference residue is exactly the residue of the stationary circle
quotient, including at both endpoints of the parameter interval. -/
theorem residue_zero_eq (hb : 2 ≤ b) {t : ℝ} {z : ℂ}
    (h : DiskMark (L.A.input (t : ℂ)) (L.B.input (t : ℂ)) z) :
    L.residue (0,t) = TauCeti.Contour.residue
      (fun w => (L.A.input (t : ℂ)).eval w/(L.B.input (t : ℂ)).eval w) z := by
  have hA : L.numerator (0,t) = L.A.input (t : ℂ) := by
    rw [numerator,movingParameter_zero,L.A.cleared_one hb]
  have hB : L.denominator (0,t) = L.B.input (t : ℂ) := by
    rw [denominator,movingParameter_zero,L.B.cleared_one hb]
  have hz : L.root (0,t)=z := by rw [root,hA,hB,diskRoot_eq h]
  have hr : (movingRadius (0,t) : ℂ)=1 := by simp [movingRadius,movingEnergy]
  rw [residue,hA,hB,hz,hr,one_mul]
  have han (p : ℂ[X]) : AnalyticAt ℂ (fun w => p.eval w) z :=
    AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p z (Set.mem_univ z)
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero (han _) (han _) h.zero
    (by rw [((L.B.input (t : ℂ)).hasDerivAt z).deriv]; exact h.simple),
    ((L.B.input (t : ℂ)).hasDerivAt z).deriv]

/-- Strict separation also persists slightly past the compact endpoints.
This supplies a connected open interval containing the original J. -/
theorem extend_reference_interval {J : Set ℝ} (hJ : IsCompact J) (hc : IsConnected J)
    (h : ∀ t ∈ J, L.Valid (0,t)) :
    ∃ a c : ℝ, J ⊆ Ioo a c ∧ ∀ t ∈ Icc a c, L.Valid (0,t) := by
  let a := sInf J
  let c := sSup J
  have eq : J = Icc a c := eq_Icc_of_connected_compact hc hJ
  have hac : a ≤ c := nonempty_Icc.mp (eq ▸ hc.nonempty)
  have ha := h a (eq.symm ▸ left_mem_Icc.mpr hac)
  have hc' := h c (eq.symm ▸ right_mem_Icc.mpr hac)
  have near (t : ℝ) (ht : L.Valid (0,t)) : ∀ᶠ u : ℝ in 𝓝 t, L.Valid (0,u) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually (L.root_analytic_persist ht).2
  obtain ⟨ra,hra,hna⟩ := eventually_nhds_iff_ball.mp (near a ha)
  obtain ⟨rc,hrc,hnc⟩ := eventually_nhds_iff_ball.mp (near c hc')
  refine ⟨a-ra/2,c+rc/2,?_,?_⟩
  · rw [eq]
    exact Icc_subset_Ioo (by linarith) (by linarith)
  · intro t ht
    by_cases h₁ : t < a
    · exact hna t (by rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr h₁)]; linarith [ht.1])
    by_cases h₂ : c < t
    · exact hnc t (by rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr h₂)]; linarith [ht.2])
    exact h t (eq.symm ▸ ⟨le_of_not_gt h₁,le_of_not_gt h₂⟩)

end OvalLift

/-- The precise R06 witness: same exact R05 inputs and count, concrete
physical polynomials for every small positive η, genuine marked ovals
past the compact endpoints, and all the selected simple residue zeros
in the physical energy variable. The padded field degree is included,
but no assertion about actual first returns is made. -/
theorem exists_quartic_moving_oval_witness {D : ℕ} (hD : 28 ≤ D) :
    let b := D/14
    let m := b^2
    let n := m/2
    ∃ (W : FrozenCircleWitness n m) (L : OvalLift b m),
      (∀ t : ℂ, L.A.input t = circleNumerator n m W.radius t ∧
        L.B.input t = circleDenominator n W.radius t) ∧
      Fintype.card (CrossingIndex n m) = quarticCount D ∧
      (∀ η : ℚ, L.T (η : ℝ) ∈ rationalPlanePolynomials ∧ L.S (η : ℝ) ∈ rationalPlanePolynomials) ∧
      (∀ η : ℝ, (L.T η).totalDegree ≤ 6*b ∧ (L.S η).totalDegree ≤ 6*b) ∧
      (∀ η ε : ℝ, ε ≠ 0 →
        let P := paddedCoefficients b D (rationalPhase W.phase) (ε : ℂ) (L.T η) (L.S η)
        P.1.totalDegree = D ∧ P.2.totalDegree < D) ∧
      ∃ a c : ℝ, W.branch.parameters ⊆ Ioo a c ∧
        (∀ t ∈ W.branch.parameters, L.residue (0,t) = circleMarkedResidue n m W.radius t) ∧
        TendstoUniformlyOn (fun η t => L.residue (η,t)) (fun t => L.residue (0,t)) (𝓝 0) (Icc a c) ∧
        TendstoUniformlyOn (fun η => deriv (fun t => L.residue (η,t)))
          (deriv (fun t => L.residue (0,t))) (𝓝 0) (Icc a c) ∧
        ∃ g : CrossingIndex n m → ℝ → ℝ,
          (∀ i, g i 0=W.parameters i ∧ AnalyticAt ℝ (g i) 0) ∧
          ∃ δ : ℝ, 0 < δ ∧ (∃ η : ℚ, (η : ℝ) ∈ Ioo 0 δ) ∧
            ∀ η ∈ Ioo 0 δ,
            (∀ t ∈ Icc a c, L.PhysicalOvalMark (η,t)) ∧
            (∀ t ∈ Icc a c, ∀ z ∈ sphere (0 : ℂ) 1,
              ‖(L.denominator (0,t)).eval z-(L.denominator (η,t)).eval z‖ <
                ‖(L.denominator (0,t)).eval z‖) ∧
            Function.Injective (fun i => 1+η*g i η) ∧
            ∀ i, g i η ∈ interior W.branch.parameters ∧
              (rationalPhase W.phase * L.physicalResidue η (1+η*g i η)).re = 0 ∧
              deriv (fun h => (rationalPhase W.phase * L.physicalResidue η h).re) (1+η*g i η) ≠ 0 := by
  dsimp only
  let b := D/14
  let m := b^2
  let n := m/2
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hn : 2 ≤ n := by
    have hm : 4 ≤ b^2 := pow_le_pow_left' hb 2
    dsimp [n,m]
    omega
  obtain ⟨W,hcard,hdegree⟩ := exists_quartic_circle_witness hD
  let A := AffineTrace.ofFamily (circleNumerator n m W.radius) (fun t => (hdegree t).2.le)
  let B := AffineTrace.ofFamily (circleDenominator n W.radius) (fun t => (hdegree t).1)
  let L : OvalLift b m := ⟨A,B⟩
  obtain ⟨a₀,a₁,b₀,b₁,hlin⟩ := circle_inputs_affine n m W.radius
  have hinput (t : ℂ) : L.A.input t = circleNumerator n m W.radius t ∧
      L.B.input t = circleDenominator n W.radius t :=
    ⟨AffineTrace.ofFamily_input (fun t => (hdegree t).2.le) ⟨a₀,a₁,fun t => (hlin t).1⟩ t,
      AffineTrace.ofFamily_input (fun t => (hdegree t).1) ⟨b₀,b₁,fun t => (hlin t).2⟩ t⟩
  have hcirc (t : ℝ) (ht : t ∈ W.branch.parameters) :
      DiskMark (L.A.input (t : ℂ)) (L.B.input (t : ℂ)) (circleMarkedRoot n W.radius t) := by
    rw [(hinput _).1,(hinput _).2]
    exact ⟨(W.marks t ht).inside,(W.marks t ht).notCenter,(W.marks t ht).zero,
      (W.marks t ht).simple,(W.marks t ht).numerator_ne_zero,(W.marks t ht).unique⟩
  have hbase (t : ℝ) (ht : t ∈ W.branch.parameters) : L.Valid (0,t) := L.valid_zero hb (hcirc t ht)
  have hres (t : ℝ) (ht : t ∈ W.branch.parameters) :
      L.residue (0,t) = circleMarkedResidue n m W.radius t := by
    rw [L.residue_zero_eq hb (hcirc t ht),(hinput _).1,(hinput _).2]
    rfl
  have hdiv : m/b=b := by dsimp [m]; rw [pow_two,Nat.mul_div_cancel _ (by omega)]
  have hcap (η : ℝ) : (L.T η).totalDegree ≤ 6*b ∧ (L.S η).totalDegree ≤ 6*b := by
    have h := L.degrees hb η
    rw [hdiv] at h
    exact ⟨h.1.trans (by omega),h.2.trans (by omega)⟩
  refine ⟨W,L,hinput,hcard,L.frozen_rational W.radius hinput,hcap,?_,?_⟩
  · intro η ε he
    exact paddedCoefficients_degree hD _ _ (by exact_mod_cast he) (hcap η).1 (hcap η).2
  have hJ := W.branch.parameters_compact hn
  obtain ⟨a,c,hJsub,hwide⟩ := L.extend_reference_interval hJ (W.branch.parameters_connected hn) hbase
  obtain ⟨hvalid,huniform,hderiv⟩ := L.compact_transfer isCompact_Icc hwide
  let F := L.weightedResidue (rationalPhase W.phase)
  have hs (i : CrossingIndex n m) : W.parameters i ∈ interior W.branch.parameters ∧
      F (0,W.parameters i)=0 ∧ deriv (fun t => F (0,t)) (W.parameters i) ≠ 0 := by
    obtain ⟨hi,hzero,hd⟩ := W.simpleZeros i
    have heq : (fun t => F (0,t)) =ᶠ[𝓝 (W.parameters i)]
        fun t => (rationalPhase W.phase * circleMarkedResidue n m W.radius t).re := by
      filter_upwards [isOpen_interior.mem_nhds hi] with t ht
      unfold F OvalLift.weightedResidue
      rw [hres t (interior_subset ht)]
    exact ⟨hi,heq.self_of_nhds.trans hzero,by rw [heq.deriv_eq]; exact hd⟩
  obtain ⟨g,hg,hevent⟩ := finite_simple_zeros_persist W.distinct
    (fun i => L.analyticAt_weightedResidue _ (hbase _ (interior_subset (hs i).1))) hs
  have all := hvalid.and ((L.compact_rouche isCompact_Icc hwide).and hevent)
  obtain ⟨δ,hδ,hall⟩ := eventually_nhds_iff_ball.mp all
  refine ⟨a,c,hJsub,hres,huniform,hderiv,g,hg,δ,hδ,exists_rat_btwn hδ,?_⟩
  intro η hη
  have hη' : η ∈ ball (0:ℝ) δ := by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hη.1]; exact hη.2
  obtain ⟨hvalid',hr,hsep,hgood⟩ := hall η hη'
  refine ⟨fun t ht => L.physicalOvalMark hb hη.1.ne' (hvalid' t ht),hr,?_,?_⟩
  · intro i j he
    exact hsep (mul_left_cancel₀ hη.1.ne' (add_left_cancel he))
  · intro i
    obtain ⟨hi,hzero,hd⟩ := hgood i
    have hmark := hvalid' _ (Ioo_subset_Icc_self (hJsub (interior_subset hi)))
    obtain ⟨hread,hderiv⟩ := L.physicalReadout hb (rationalPhase W.phase) hη.1.ne' hmark
    exact ⟨hi,hread.trans hzero,by rw [hderiv]; exact div_ne_zero hd hη.1.ne'⟩

end SingleResidueQuartic.Lower
