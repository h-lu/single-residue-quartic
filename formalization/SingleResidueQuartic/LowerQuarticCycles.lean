module

public import SingleResidueQuartic.LowerGenuineFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The exact frozen lower family and its simultaneous cycles

One rational η, one rational circle and phase, one fixed polynomial
family, and one compact counting interval are chosen before ε. Every
selected physical residue zero has a branch of actual hyperbolic first
returns for all sufficiently small positive ε. Only after obtaining
these distinct nested closed trajectories do we take the per-family
limsup and the genuine-class supremum.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open Set Filter Function PlanarDynamics
open scoped Topology

abbrev QuarticIndex (D : ℕ) := CrossingIndex ((D/14)^2/2) ((D/14)^2)

theorem quarticIndex_card (D : ℕ) : Fintype.card (QuarticIndex D)=quarticCount D := by
  simp [QuarticIndex,quarticCount]

/-- A witness in the exact R04 genuine class, together with its continued
actual periodic orbits. The field, mark, interval and phase equal the
frozen §5 choices. All ε-dependent choices follow the choice of family. -/
structure FrozenQuarticCycles (D : ℕ) where
  circle : FrozenCircleWitness ((D/14)^2/2) ((D/14)^2)
  lift : OvalLift (D/14) ((D/14)^2)
  η : ℚ
  η_pos : 0<(η:ℝ)
  inputs : ∀ t : ℂ, lift.A.input t=circleNumerator ((D/14)^2/2) ((D/14)^2) circle.radius t ∧
    lift.B.input t=circleDenominator ((D/14)^2/2) circle.radius t
  family : ResidueReturnFamily D
  genuine : family.Genuine
  fieldX_eq : family.fieldX=physicalFieldX (D/14) D (rationalPhase circle.phase) (lift.T η) (lift.S η)
  fieldY_eq : family.fieldY=physicalFieldY (D/14) D (rationalPhase circle.phase) (lift.T η) (lift.S η)
  field_rational : RationalQuadraticFamily family.fieldX ∧ RationalQuadraticFamily family.fieldY
  degree_exact : ∀ ε : ℝ, ε≠0 → (family.fieldY ε).totalDegree=D
  energy_eq : family.H=shearedEnergy (D/14)
  differential_eq : family.P=differentialCoefficient (D/14) (lift.T η) 0 ∧
    family.Q=differentialCoefficient (D/14) (lift.T η) 1 ∧ family.S=lift.S η
  mark_eq : family.z=lift.physicalMark η
  phase_eq : family.μ=rationalPhase circle.phase ∧ family.c=0 ∧ family.u=fun _ => 2*Real.pi
  section_eq : family.launch=realLaunch (D/14) ∧ family.sectionLabels=family.J
  interval_eq : family.interval=(fun t : ℝ => 1+(η:ℝ)*t) '' circle.branch.parameters
  open_interval : ∃ a c : ℝ, circle.branch.parameters⊆Ioo a c ∧ family.J=Ioo (1+(η:ℝ)*a) (1+(η:ℝ)*c)
  valid_mark : ∀ h∈family.J, lift.PhysicalOvalMark ((η:ℝ),(h-1)/(η:ℝ))
  return_eq : family.ret=shearedReturn (D/14) D (rationalPhase circle.phase) (lift.T η) (lift.S η) family.J
  firstIntegral : ∀ q, fderiv ℝ (realEnergy (D/14)) q (family.field 0 q)=0
  annulus_connected : IsOpen {q : ℝ × ℝ | realEnergy (D/14) q∈family.J} ∧
    IsConnected {q : ℝ × ℝ | realEnergy (D/14) q∈family.J}
  initial : QuarticIndex D → ℝ
  initial_injective : Injective initial
  initial_simple : ∀ i, initial i∈interior family.interval ∧ family.variation (initial i)=0 ∧
    deriv family.variation (initial i)≠0
  branches : QuarticIndex D → ℝ → ℝ
  branch_initial : ∀ i, branches i 0=initial i ∧ AnalyticAt ℝ (branches i) 0
  threshold : ℝ
  threshold_pos : 0<threshold
  cycles : ∀ ε∈Ioo 0 threshold, Injective (fun i => branches i ε) ∧
    (∀ i, branches i ε∈interior family.interval) ∧
    ∃ C : ∀ i, ShearedHyperbolicCycle (D/14) D (rationalPhase circle.phase)
        (lift.T η) (lift.S η) family.J ε (branches i ε),
      OneNest ((shearChart (D/14)).symm 0) (fun i => (C i).image)

set_option maxHeartbeats 1200000 in
theorem exists_frozen_quartic_cycles {D : ℕ} (hD : 28≤D) (hL : 0<quarticCount D) :
    Nonempty (FrozenQuarticCycles D) := by
  classical
  let b := D/14
  let m := b^2
  let n := m/2
  have hb : 2≤b := by dsimp [b]; omega
  have hn : 2≤n := by
    have : 4≤b^2 := pow_le_pow_left' hb 2
    dsimp [n,m]
    omega
  obtain ⟨W,L,hinput,hcard,hrat,hcap,_,a,c,hwide,_,_,_,g,hg,δ,hδ,hηrat,hall⟩ :=
    exists_quartic_moving_oval_witness hD
  obtain ⟨η,hη⟩ := hηrat
  have he : (η:ℝ)≠0 := hη.1.ne'
  obtain ⟨hmark,_,hsep,hzeros⟩ := hall (η:ℝ) hη
  let μ := rationalPhase W.phase
  have hμ : μ≠0 := by
    intro heq
    have h := congrArg Complex.re heq
    simp [μ] at h
  let f := fun t : ℝ => 1+(η:ℝ)*t
  have hf : StrictMono f := by
    intro u v huv
    dsimp [f]
    exact add_lt_add_right (mul_lt_mul_of_pos_left huv hη.1) 1
  let J := Ioo (f a) (f c)
  have hJ : IsOpen J := isOpen_Ioo
  have hconn : IsPreconnected J := isPreconnected_Ioo
  have hpre (h : ℝ) : f ((h-1)/(η:ℝ))=h := by
    dsimp [f]
    field_simp
    ring
  have hvalid (h : ℝ) (hh : h∈J) : L.PhysicalOvalMark ((η:ℝ),(h-1)/(η:ℝ)) := by
    apply hmark
    have hft : f ((h-1)/(η:ℝ))∈Ioo (f a) (f c) := by rw [hpre]; exact hh
    exact ⟨(hf.lt_iff_lt.mp hft.1).le,(hf.lt_iff_lt.mp hft.2).le⟩
  have hvalid' (h : ℝ) (hh : h∈J) := (hvalid h hh).valid
  have hAnn := L.regularAnnulus hb he hJ hvalid'
  let l := sInf W.branch.parameters
  let r := sSup W.branch.parameters
  have hparam : W.branch.parameters=Icc l r :=
    eq_Icc_of_connected_compact (W.branch.parameters_connected hn) (W.branch.parameters_compact hn)
  let I := Icc (f l) (f r)
  have hIeq : I=f '' W.branch.parameters := by
    rw [hparam]
    ext h
    constructor
    · intro hh
      refine ⟨(h-1)/(η:ℝ),?_,hpre h⟩
      have hh' : f ((h-1)/(η:ℝ))∈Icc (f l) (f r) := by rw [hpre]; exact hh
      exact ⟨hf.le_iff_le.mp hh'.1,hf.le_iff_le.mp hh'.2⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨hf.monotone ht.1,hf.monotone ht.2⟩
  have hI : I⊆J := by
    rw [hIeq]
    rintro h ⟨t,ht,rfl⟩
    exact ⟨hf (hwide ht).1,hf (hwide ht).2⟩
  let v : QuarticIndex D → ℝ := fun i => f (g i η)
  have hroot (i : QuarticIndex D) : v i∈interior I ∧
      (μ*L.physicalResidue η (v i)).re=0 ∧
      deriv (fun h => (μ*L.physicalResidue η h).re) (v i)≠0 := by
    obtain ⟨hi,hzero,hder⟩ := hzeros i
    rw [hparam,interior_Icc] at hi
    change v i∈interior (Icc (f l) (f r)) ∧ _
    rw [interior_Icc]
    exact ⟨⟨hf hi.1,hf hi.2⟩,hzero,hder⟩
  have hnonempty : Nonempty (QuarticIndex D) := Fintype.card_pos_iff.mp (quarticIndex_card D ▸ hL)
  let i₀ := Classical.choice hnonempty
  have hIpos : f l<f r := by
    have hi := (hroot i₀).1
    change v i₀∈interior (Icc (f l) (f r)) at hi
    rw [interior_Icc] at hi
    exact hi.1.trans hi.2
  have hne : ∃ h∈J, (μ*L.physicalResidue η h).re≠0 := by
    by_contra! h
    have hmem := hI (interior_subset (hroot i₀).1)
    have heq : (fun h => (μ*L.physicalResidue η h).re) =ᶠ[𝓝 (v i₀)] fun _ => 0 :=
      Filter.Eventually.mono (hJ.mem_nhds hmem) h
    exact (hroot i₀).2.2 (heq.deriv_eq.trans (by simp))
  have hdegree (e : ℝ) := physicalField_degree hD μ (hcap η).1 (hcap η).2 e
  have hdegree' : ∀ e, (physicalFieldX b D μ (L.T η) (L.S η) e).totalDegree≤D ∧
      (physicalFieldY b D μ (L.T η) (L.S η) e).totalDegree≤D :=
    fun e => ⟨(hdegree e).1,(hdegree e).2.1⟩
  let ret := shearedReturn b D μ (L.T η) (L.S η) J
  have hM : EqOn (firstVariation ret) (fun h => 2*Real.pi*(μ*L.physicalResidue η h).re) J :=
    fun h hh => L.actual_firstVariation_eq_residue hb D μ he hJ hvalid' hdegree' hh
  have hsimp (i : QuarticIndex D) : v i∈interior I ∧ firstVariation ret (v i)=0 ∧
      deriv (firstVariation ret) (v i)≠0 := by
    have hi := hroot i
    have hj := hI (interior_subset hi.1)
    refine ⟨hi.1,(hM hj).trans ?_,?_⟩
    · change 2*Real.pi*(μ*L.physicalResidue η (v i)).re=0
      rw [hi.2.1,mul_zero]
    have heq := hM.eventuallyEq_of_mem (hJ.mem_nhds hj)
    rw [heq.deriv_eq]
    change deriv (fun h => (2*Real.pi)* (μ*L.physicalResidue η h).re) (v i)≠0
    rw [deriv_const_mul_field]
    exact mul_ne_zero Real.two_pi_pos.ne' hi.2.2
  obtain ⟨q,hq,hcycles⟩ := finite_simple_variations_realize hAnn hI hdegree' hsep hsimp
  obtain ⟨d,hd,hsmall⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp hcycles
  let F := L.returnFamily hD μ hμ (η:ℝ) he (hcap η).1 (hcap η).2 J hJ hconn
    (f l) (f r) hIpos hI hvalid' hne
  have hFret : F.ret=ret := L.returnFamily_ret hD μ hμ (η:ℝ) he (hcap η).1 (hcap η).2
    J hJ hconn (f l) (f r) hIpos hI hvalid' hne
  have hFgen : F.Genuine := L.returnFamily_genuine hD μ hμ (η:ℝ) he (hcap η).1 (hcap η).2
    J hJ hconn (f l) (f r) hIpos hI hvalid' hne
  refine ⟨{
    circle := W
    lift := L
    η := η
    η_pos := hη.1
    inputs := hinput
    family := F
    genuine := hFgen
    fieldX_eq := rfl
    fieldY_eq := rfl
    field_rational := physicalField_rational b D (rationalPhase_rational _) (hrat η).1 (hrat η).2
    degree_exact := fun e he => (hdegree e).2.2 he
    energy_eq := rfl
    differential_eq := ⟨rfl,rfl,rfl⟩
    mark_eq := rfl
    phase_eq := ⟨rfl,rfl,rfl⟩
    section_eq := ⟨rfl,rfl⟩
    interval_eq := hIeq
    open_interval := ⟨a,c,hwide,rfl⟩
    valid_mark := hvalid
    return_eq := hFret
    firstIntegral := realEnergy_firstIntegral b D μ (L.T η) (L.S η)
    annulus_connected := ?_
    initial := v
    initial_injective := hsep
    initial_simple := ?_
    branches := q
    branch_initial := hq
    threshold := d
    threshold_pos := hd
    cycles := fun ε he => hsmall he
  }⟩
  · have hnon : J.Nonempty := ⟨v i₀,hI (interior_subset (hroot i₀).1)⟩
    exact regularAnnulus_connected hAnn ⟨hnon,hconn⟩
  · intro i
    change v i∈interior I ∧ firstVariation F.ret (v i)=0 ∧ deriv (firstVariation F.ret) (v i)≠0
    rw [hFret]
    exact hsimp i

namespace FrozenQuarticCycles

variable {D : ℕ} (C : FrozenQuarticCycles D)

theorem regularAnnulus (C : FrozenQuarticCycles D) :
    RegularAnnulus (D/14) (C.lift.S C.η) C.family.J := by
  have hE (h : ℝ) : movingEnergy ((C.η:ℝ),(h-1)/(C.η:ℝ))=h := by
    have he : (C.η:ℝ)≠0 := C.η_pos.ne'
    unfold movingEnergy
    field_simp
    ring
  refine ⟨C.family.J_open,fun h hh => ?_,fun q hq => ?_⟩
  · have hp := (C.valid_mark h hh).valid.positive
    rwa [hE] at hp
  · have hm := C.valid_mark _ hq
    exact hm.real_no_zero q.1 q.2 (by rw [hE]; rfl)

/-- On a single threshold all continued labels are realized by actual
isolated periodic orbits, with nonunit transverse return multipliers
and strictly nested unique bounded interiors. -/
theorem actual_nested_limit_cycles (C : FrozenQuarticCycles D) {ε : ℝ}
    (he : ε∈Ioo 0 C.threshold) :
    Injective (fun i => C.branches i ε) ∧ (∀ i, C.branches i ε∈interior C.family.interval) ∧
    ∃ B : ∀ i, ShearedHyperbolicCycle (D/14) D (rationalPhase C.circle.phase)
        (C.lift.T C.η) (C.lift.S C.η) C.family.J ε (C.branches i ε),
      OneNest ((shearChart (D/14)).symm 0) (fun i => (B i).image) ∧
      ∀ i, (B i).IsActualLimitCycle := by
  obtain ⟨hinj,hlabels,B,hnest⟩ := C.cycles ε he
  exact ⟨hinj,hlabels,B,hnest,fun i => (B i).isActualLimitCycle C.regularAnnulus⟩

/-- Count only the already constructed genuine hyperbolic fixed points.
Their labels are distinct in the one closed interval of this family. -/
theorem count_actual_fixed_points {ε : ℝ} (he : ε∈Ioo 0 C.threshold) :
    (quarticCount D : ℕ∞) ≤ {h∈C.family.interval | C.family.ret (ε,h)=h}.encard := by
  obtain ⟨hinj,hlabels,cycles,_,_⟩ := C.actual_nested_limit_cycles he
  have hsub : range (fun i => C.branches i ε) ⊆ {h∈C.family.interval | C.family.ret (ε,h)=h} := by
    rintro _ ⟨i,rfl⟩
    exact ⟨interior_subset (hlabels i),C.return_eq ▸ (cycles i).fixed⟩
  have heq : (range fun i => C.branches i ε).encard = (quarticCount D : ℕ∞) := by
    rw [hinj.encard_range,ENat.card_eq_coe_fintype_card,quarticIndex_card]
  rw [← heq]
  exact encard_le_encard hsub

/-- One-family right limsup, before taking the supremum. -/
theorem limsup_lower : (quarticCount D : ℕ∞) ≤ fixedPointLimsup C.family.ret C.family.interval := by
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε∈Ioo 0 C.threshold :=
    (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0<ε from self_mem_nhdsWithin).and
      ((gt_mem_nhds C.threshold_pos).filter_mono nhdsWithin_le_nhds)
  unfold fixedPointLimsup
  apply le_limsup_of_le isBounded_le_of_top
  intro k hk
  exact ((he.mono fun _ he => C.count_actual_fixed_points he).and hk).exists.elim
    (fun ε h => h.1.trans h.2)

end FrozenQuarticCycles

/-- Exact finite lower bound in the SAME genuine supremum as R04. -/
theorem quarticCount_le_genuine_fixedPointSup {D : ℕ} (hD : 28≤D) (hL : 0<quarticCount D) :
    (quarticCount D : ℕ∞) ≤ fixedPointSup (fun x : {F : ResidueReturnFamily D // F.Genuine} => x.val) := by
  obtain ⟨C⟩ := exists_frozen_quartic_cycles hD hL
  exact C.limsup_lower.trans (le_iSup (fun x : {F : ResidueReturnFamily D // F.Genuine} =>
    fixedPointLimsup x.val.ret x.val.interval) ⟨C.family,C.genuine⟩)

/-- The relaxed class contains the same one-family example. -/
theorem quarticCount_le_relaxed_fixedPointSup {D : ℕ} (hD : 28≤D) (hL : 0<quarticCount D) :
    (quarticCount D : ℕ∞) ≤ fixedPointSup (id : ResidueReturnFamily D → ResidueReturnFamily D) := by
  obtain ⟨C⟩ := exists_frozen_quartic_cycles hD hL
  exact C.limsup_lower.trans (le_iSup (fun F : ResidueReturnFamily D =>
    fixedPointLimsup F.ret F.interval) C.family)

end SingleResidueQuartic.Lower
