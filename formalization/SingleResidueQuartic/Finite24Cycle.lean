module

public import SingleResidueQuartic.Finite24Physical
public import SingleResidueQuartic.LowerCycleIsolation
import TauCeti.Analysis.ODE.Gluing
import TauCeti.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Closing and isolating the fixed degree-24 physical turn

The comparison in Finite24Comparison is used at exactly lambdaStar.
Isolation is among images of actual periodic solutions: a compact
nonempty set of their positive-ray labels is preserved by the return,
and every label other than the certified fixed point moves strictly
closer to it. No qualitative perturbation-persistence assumption is used.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Set Filter Function
open scoped Topology ContDiff NNReal

/-- A closed window with within-interval solutions at its two endpoints
can use the existing closed-flight extension. Affine endpoint tangents
serve only to obtain ordinary derivatives there, not to posit extra
trajectory segments outside the window. -/
theorem exists_periodicExtension_of_within {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {V : E → E} {f : ℝ → E} {τ : ℝ}
    (hτ : 0 < τ) (hf : IsIntegralCurveOn f (fun _ => V) (Icc 0 τ)) (hclose : f τ=f 0) :
    ∃ γ : ℝ → E, Periodic γ τ ∧ EqOn γ f (Icc 0 τ) ∧
      IsIntegralCurve γ (fun _ => V) ∧ range γ=f '' Icc 0 τ := by
  let E₀ : ℝ → E := fun t => f 0+t • V (f 0)
  let E₁ : ℝ → E := fun t => f τ+(t-τ) • V (f τ)
  have h₀ : E₀ 0=f 0 := by simp [E₀]
  have h₁ : f τ=E₁ τ := by simp [E₁]
  have hd₀ (t : ℝ) (ht : t∈Icc 0 τ) (hle : t≤0) :
      HasDerivWithinAt E₀ (V (E₀ t)) (Iic 0) t := by
    have he : t=0 := le_antisymm hle ht.1
    subst t
    simpa [E₀] using (((hasDerivAt_id (0:ℝ)).smul_const (V (f 0))).const_add (f 0)).hasDerivWithinAt
  have hd₁ (t : ℝ) (ht : t∈Icc 0 τ) (hle : τ≤t) :
      HasDerivWithinAt E₁ (V (E₁ t)) (Ici τ) t := by
    have he : t=τ := le_antisymm ht.2 hle
    subst t
    simpa [E₁] using ((((hasDerivAt_id τ).sub_const τ).smul_const (V (f τ))).const_add (f τ)).hasDerivWithinAt
  obtain ⟨F,_,hmid,_,hd⟩ := TauCeti.exists_eq_hasDerivAt_of_hasDerivWithinAt_Icc
    (v := fun _ => V) (I := Icc 0 τ) hτ.le h₀ h₁ hd₀ hf hd₁
  have hFclose : F τ=F 0 := by
    rw [hmid τ ⟨hτ.le,le_rfl⟩,hmid 0 ⟨le_rfl,hτ.le⟩,hclose]
  obtain ⟨γ,hper,hagree,hode,himage⟩ := exists_periodicExtension hτ hd hFclose
  have heq : EqOn F f (Icc 0 τ) := fun t ht => hmid t ht
  exact ⟨γ,hper,hagree.trans heq,hode,himage.trans heq.image_eq⟩

namespace Finite24

open SingleResidueQuartic.Lower PlanarDynamics

private theorem fixed_return_strictly_closer {u v : ℝ}
    (hu : |u| < (widthQ:ℝ)) (hv : |v| ≤ (widthQ:ℝ))
    (hfix : angularInputReturn lambdaStar u=u) (hne : v≠u) :
    |angularInputReturn lambdaStar v-u| < |v-u| := by
  let P := angularInputReturn lambdaStar
  change P u=u at hfix
  let J := Icc (-(widthQ:ℝ)) (widthQ:ℝ)
  have hl : |lambdaStar| < lambdaRadius := by
    rw [abs_of_pos lambdaStar_pos]
    exact lambdaStar_lt_radius
  have hder (x) (hx : x∈J) : HasDerivAt P (deriv P x) x := by
    have hd := angularInputReturn_hasDerivAt hl ((abs_le.mpr hx).trans_lt width_lt_initialRadius)
    exact hd.congr_deriv hd.deriv.symm
  have hc : ContinuousOn P J := fun x hx => (hder x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn P J := strictMonoOn_of_deriv_pos (convex_Icc ..) hc fun x hx =>
    (angularInputReturn_multiplier (abs_le.mpr (interior_subset hx))).1
  have hanti : StrictAntiOn (fun x => P x-x) J := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (hc.sub continuous_id.continuousOn)
    intro x hx
    have hx' := interior_subset hx
    rw [((hder x hx').sub (hasDerivAt_id x)).deriv]
    linarith [(angularInputReturn_multiplier (abs_le.mpr hx')).2]
  have hu' : u∈J := abs_le.mp hu.le
  have hv' : v∈J := abs_le.mp hv
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hp : P v < u := (hmono hv' hu' hlt).trans_eq hfix
    have hP : v < P v := by
      have h := hanti hv' hu' hlt
      change P u-u < P v-v at h
      rw [hfix] at h
      linarith
    change |P v-u| < |v-u|
    rw [abs_of_neg (sub_neg.mpr hp),abs_of_neg (sub_neg.mpr hlt)]
    linarith
  · have hp : u < P v := hfix ▸ hmono hu' hv' hgt
    have hP : P v < v := by
      have h := hanti hu' hv' hgt
      change P v-v < P u-u at h
      rw [hfix] at h
      linarith
    change |P v-u| < |v-u|
    rw [abs_of_pos (sub_pos.mpr hp),abs_of_pos (sub_pos.mpr hgt)]
    linarith

/-- Quantitative attraction of the actual angular-energy return on the
entire closed bracket. The margin is inherited from the strict residue
slope and the already proved Cauchy error, not from qualitative stability. -/
theorem fixed_angularReturn_bracket_contraction :
    let J := Icc (-(widthQ:ℝ)) (widthQ:ℝ)
    let k := 1-2*Real.pi*lambdaStar/200000
    0 ≤ k ∧ k<1 ∧ MapsTo (angularInputReturn lambdaStar) J J ∧
      ∀ v∈J, ∀ w∈J, |angularInputReturn lambdaStar v-angularInputReturn lambdaStar w| ≤ k*|v-w| := by
  dsimp only
  let J := Icc (-(widthQ:ℝ)) (widthQ:ℝ)
  let P := angularInputReturn lambdaStar
  let k := 1-2*Real.pi*lambdaStar/200000
  have hl : |lambdaStar| < lambdaRadius := by
    rw [abs_of_pos lambdaStar_pos]
    exact lambdaStar_lt_radius
  have hder (v : ℝ) (hv : v∈J) : HasDerivAt P (deriv P v) v := by
    have hd := angularInputReturn_hasDerivAt hl ((abs_le.mpr hv).trans_lt width_lt_initialRadius)
    exact hd.congr_deriv hd.deriv.symm
  have hmono : StrictMonoOn P J := strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun v hv => (hder v hv).continuousAt.continuousWithinAt)
    (fun v hv => (angularInputReturn_multiplier (abs_le.mpr (interior_subset hv))).1)
  have hscale : 0 < 2*Real.pi*lambdaStar :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) lambdaStar_pos
  have hupper (v : ℝ) (hv : v∈J) : deriv P v ≤ k := by
    have hh := (abs_lt.mp (fixed_displacement_derivative_error_real (abs_le.mpr hv))).2
    have hr : deriv realResidue v < -1/100000 := (real_residue_derivative_bounds (abs_le.mpr hv)).2
    have hsmall : (1/2^205:ℝ)<1/200000 := by norm_num
    have hs : deriv (realDisplacement lambdaStar) v < -(1/200000:ℝ) := by linarith
    change deriv (angularInputReturn lambdaStar) v ≤ k
    rw [(angularInputReturn_hasDerivAt hl ((abs_le.mpr hv).trans_lt width_lt_initialRadius)).deriv]
    unfold k
    linarith [mul_lt_mul_of_pos_left hs hscale]
  have hz : |(0:ℝ)| ≤ (widthQ:ℝ) := by norm_num [widthQ]
  have hk₀ : 0 ≤ k :=
    (angularInputReturn_multiplier hz).1.le.trans (hupper 0 (abs_le.mp hz))
  have hk₁ : k < 1 := by unfold k; linarith [div_pos hscale (by norm_num : (0:ℝ)<200000)]
  have hw : 0 ≤ (widthQ:ℝ) := by norm_num [widthQ]
  have hleft : -(widthQ:ℝ)∈J := ⟨le_rfl,by linarith⟩
  have hright : (widthQ:ℝ)∈J := ⟨by linarith,le_rfl⟩
  have hmaps : MapsTo P J J := by
    intro v hv
    have h₁ := hmono.monotoneOn hleft hv hv.1
    have h₂ := hmono.monotoneOn hv hright hv.2
    have h₃ := angularInputReturn_eq (real_fixed_parameters
      ((abs_le.mpr hleft).trans_lt width_lt_initialRadius))
    have h₄ := angularInputReturn_eq (real_fixed_parameters
      ((abs_le.mpr hright).trans_lt width_lt_initialRadius))
    change _ ≤ P v at h₁
    change P v ≤ _ at h₂
    have hl' : -(widthQ:ℝ) ≤ P (-(widthQ:ℝ)) := by
      change -(widthQ:ℝ) ≤ angularInputReturn lambdaStar (-(widthQ:ℝ))
      rw [h₃]
      linarith [mul_pos hscale fixed_displacement_signs.1]
    have hr' : P (widthQ:ℝ) ≤ (widthQ:ℝ) := by
      change angularInputReturn lambdaStar (widthQ:ℝ) ≤ (widthQ:ℝ)
      rw [h₄]
      linarith [mul_neg_of_pos_of_neg hscale fixed_displacement_signs.2]
    exact ⟨hl'.trans h₁,h₂.trans hr'⟩
  refine ⟨hk₀,hk₁,hmaps,?_⟩
  intro v hv w hw'
  have hnorm (x : ℝ) (hx : x∈J) : ‖deriv P x‖ ≤ k := by
    rw [Real.norm_eq_abs,abs_of_pos (angularInputReturn_multiplier (abs_le.mpr hx)).1]
    exact hupper x hx
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-(widthQ:ℝ)) (widthQ:ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hder x hx).differentiableAt) hnorm hw' hv

/-- Starting anywhere on the certified real bracket, successive genuine
physical-energy returns converge to the fixed energy. -/
theorem fixedEnergyReturn_attracts_bracket {u v : ℝ}
    (hu : |u| < (widthQ:ℝ)) (hfix : angularInputReturn lambdaStar u=u)
    (hv : |v| ≤ (widthQ:ℝ)) :
    Tendsto (fun n : ℕ => fixedEnergyReturn^[n] (hReal v)) atTop (𝓝 (hReal u)) := by
  let J := Icc (-(widthQ:ℝ)) (widthQ:ℝ)
  let P := angularInputReturn lambdaStar
  obtain ⟨hk₀,hk₁,hmap,hlip⟩ := fixed_angularReturn_bracket_contraction
  let k : ℝ≥0 := ⟨1-2*Real.pi*lambdaStar/200000,hk₀⟩
  let _ : CompleteSpace J := isClosed_Icc.completeSpace_coe
  let _ : Nonempty J := ⟨⟨u,abs_le.mp hu.le⟩⟩
  let Q (x : J) : J := ⟨P x,hmap x.2⟩
  let a : J := ⟨u,abs_le.mp hu.le⟩
  let b : J := ⟨v,abs_le.mp hv⟩
  have hc : ContractingWith k Q := by
    refine ⟨hk₁,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (P (x:ℝ)) (P (y:ℝ)) ≤ (k:ℝ)*dist (x:ℝ) (y:ℝ)
    rw [Real.dist_eq,Real.dist_eq]
    change |angularInputReturn lambdaStar (x:ℝ)-angularInputReturn lambdaStar (y:ℝ)| ≤
      (1-2*Real.pi*lambdaStar/200000)*|(x:ℝ)-(y:ℝ)|
    exact hlip x x.2 y y.2
  have ha : IsFixedPt Q a := Subtype.ext hfix
  have ht := hc.tendsto_iterate_fixedPoint b
  rw [← hc.fixedPoint_unique ha] at ht
  have ht' := continuous_subtype_val.continuousAt.tendsto.comp ht
  have he (n : ℕ) : ((Q^[n]) b : ℝ)=(P^[n]) v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change P (((Q^[n]) b : J) : ℝ) = P ((P^[n]) v)
      rw [ih]
  have htP : Tendsto (fun n : ℕ => (P^[n]) v) atTop (𝓝 u) := by
    simpa only [Function.comp_def,he] using ht'
  have hreal : Continuous hReal := by unfold hReal; fun_prop
  have hei (n : ℕ) : (fixedEnergyReturn^[n]) (hReal v)=hReal ((P^[n]) v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      exact actual_fixed_energy_return
        ((abs_le.mpr (hmap.iterate n (abs_le.mp hv))).trans_lt width_lt_initialRadius)
  simpa only [Function.comp_def,← hei] using hreal.continuousAt.tendsto.comp htP

private theorem shifted_curve {V : (ℝ × ℝ) → ℝ × ℝ} {ψ : ℝ → ℝ × ℝ}
    (hψ : IsIntegralCurve ψ (fun _ => V)) (s : ℝ) :
    IsIntegralCurve (fun t => ψ (s+t)) (fun _ => V) := by
  intro t
  simpa only [Function.comp_def,id_eq,one_smul] using
    ((hψ (s+t)).scomp (h := fun r => s+r) t ((hasDerivAt_id t).const_add s))

set_option maxHeartbeats 1000000 in
/-- Isolation from all other periodic trajectories contained in an open
neighborhood of this physical orbit. The compact label-set argument
requires only the already constructed exact return and its multiplier. -/
theorem isolated_fixedPhysicalTurn {u τ : ℝ} {f γ : ℝ → ℝ × ℝ}
    (hu : |u| < (widthQ:ℝ)) (hτ : 0 < τ)
    (hfix : angularInputReturn lambdaStar u=u)
    (h0 : f 0=realLaunch 2 (hReal u)) (hclose : f τ=f 0)
    (havoid : ∀ t∈Ioo 0 τ, f t∉realLaunch 2 '' Ioi 0)
    (hpos : ∀ t∈Icc 0 τ, 0 < realEnergy 2 (f t) ∧
      0 < angularK 2 24 1 T S (epsilonQ:ℝ) (f t))
    (hγ : IsIntegralCurve γ (fun _ => physicalField 2 24 1 T S (epsilonQ:ℝ)))
    (hγ0 : γ 0=f 0) (himage : range γ=f '' Icc 0 τ) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ⊆U ∧
      ∀ ψ : ℝ → ℝ × ℝ, ∀ p : ℝ, 0<p → Periodic ψ p →
        IsIntegralCurve ψ (fun _ => physicalField 2 24 1 T S (epsilonQ:ℝ)) →
        range ψ⊆U → range ψ=range γ := by
  let dir := fun q : ℝ × ℝ => direction (realCoordinate 2 q)
  let U := {q : ℝ × ℝ | 0 < realEnergy 2 q ∧
    0 < angularK 2 24 1 T S (epsilonQ:ℝ) q ∧
    (dir q ≠ 1 ∨ |energyInput (realEnergy 2 q)| < (widthQ:ℝ))}
  have hdirAt (q : ℝ × ℝ) (hq : 0 < realEnergy 2 q) : ContinuousAt dir q := by
    have hne : realCoordinate 2 q≠0 := by
      intro h
      have he := realCoordinate_normSq 2 q
      rw [h,Complex.normSq_zero] at he
      linarith
    exact (continuousAt_direction (hz:=hne)).comp (analyticAt_realCoordinate 2 q).continuousAt
  have hopen : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    have he := (continuous_realEnergy 2).continuousAt (x:=q)
    have hk := (continuousAt_angularK 2 24 1 T S ((epsilonQ:ℝ),q) hq.1).comp
      (f:=fun y : ℝ × ℝ => ((epsilonQ:ℝ),y)) (x:=q) (continuousAt_const.prodMk continuousAt_id)
    have hA := he.eventually (lt_mem_nhds hq.1)
    have hK := hk.eventually (lt_mem_nhds hq.2.1)
    rcases hq.2.2 with h | h
    · have hd := (hdirAt q hq.1).eventually_ne h
      filter_upwards [hA,hK,hd] with y ha hk hd
      exact ⟨ha,hk,Or.inl hd⟩
    · have hV := (continuous_energyInput.continuousAt.comp he).abs.eventually (gt_mem_nhds h)
      filter_upwards [hA,hK,hV] with y ha hk hv
      exact ⟨ha,hk,Or.inr hv⟩
  have hlaunchEnergy : realEnergy 2 (f 0)=hReal u := by
    have hp := (hpos 0 ⟨le_rfl,hτ.le⟩).1
    rw [h0] at hp ⊢
    have hh : 0 < hReal u := by
      have h := energy_re_pos (u := (u:ℂ))
        (by have h' : (widthQ:ℝ) < (tubeQ:ℝ) := by norm_num [widthQ,tubeQ]
            simpa using hu.le.trans h'.le)
      simpa only [energy_ofReal, Complex.ofReal_re] using h
    exact launch_energy 2 hh.le
  have hsub : range γ⊆U := by
    rw [himage]
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨(hpos t ht).1,(hpos t ht).2,?_⟩
    by_cases hd : dir (f t)=1
    · right
      have hs := ShearedTurnAt.section_of_direction (b:=2) (J:=Ioi 0) Subset.rfl
        (hpos t ht).1 hd
      have he : t=0 ∨ t=τ := by
        rcases ht.1.eq_or_lt with h | h
        · exact Or.inl h.symm
        rcases ht.2.lt_or_eq with h' | h'
        · exact (havoid t ⟨h,h'⟩ hs).elim
        · exact Or.inr h'
      have he' : f t=f 0 := by rcases he with rfl | rfl; exact rfl; exact hclose
      rw [he',hlaunchEnergy,energyInput_hReal]
      exact hu
    · exact Or.inl hd
  refine ⟨U,hopen,hsub,?_⟩
  intro ψ p hp hper hψ hψU
  have hprops (t : ℝ) : ψ t∈U := hψU (mem_range_self t)
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun t => (hψ t).continuousAt
  have hdir : Continuous (dir ∘ ψ) := continuous_iff_continuousAt.mpr fun t =>
    (hdirAt _ (hprops t).1).comp hψc.continuousAt
  let times := Icc 0 p ∩ (dir ∘ ψ) ⁻¹' {1}
  let label (t : ℝ) := energyInput (realEnergy 2 (ψ t))
  let labels := label '' times
  have hlabelc : Continuous label := continuous_energyInput.comp ((continuous_realEnergy 2).comp hψc)
  have hcompact : IsCompact labels :=
    (isCompact_Icc.inter_right (isClosed_singleton.preimage hdir)).image hlabelc
  have hlabel (v : ℝ) : v∈labels ↔
      ∃ t : ℝ, ψ t∈realLaunch 2 '' Ioi 0 ∧ label t=v := by
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,ShearedTurnAt.section_of_direction (b:=2) (J:=Ioi 0)
        Subset.rfl (hprops t).1 ht.2,rfl⟩
    · rintro ⟨t,ht,he⟩
      have him : ψ t∈ψ '' Icc 0 p := by
        rw [show ψ '' Icc 0 p=range ψ by simpa only [zero_add] using hper.image_Icc hp 0]
        exact mem_range_self t
      obtain ⟨s,hs,heq⟩ := him
      refine ⟨s,⟨hs,?_⟩,?_⟩
      · change dir (ψ s)=1
        rw [heq]
        exact ShearedTurnAt.direction_section (b:=2) (J:=Ioi 0) Subset.rfl ht
      · change energyInput (realEnergy 2 (ψ s))=v
        rw [heq]
        exact he
  have hlabelBound (v : ℝ) (hv : v∈labels) : |v| < (widthQ:ℝ) := by
    obtain ⟨s,hs,he⟩ := (hlabel v).mp hv
    have hd := ShearedTurnAt.direction_section (b:=2) (J:=Ioi 0) Subset.rfl hs
    exact he ▸ ((hprops s).2.2.resolve_left (fun hn => hn hd))
  have hnonempty : labels.Nonempty := by
    obtain ⟨θ,hθ,hm,hphase⟩ := positive_angle_lift_of_solution hp hψ
      (fun t _ => (hprops t).1) (fun t _ => (hprops t).2.1)
    have ha : (0:ℝ)∈Icc 0 p := ⟨le_rfl,hp.le⟩
    have hb : p∈Icc 0 p := ⟨hp.le,le_rfl⟩
    have hψp : ψ p=ψ 0 := by simpa only [zero_add] using hper 0
    have hhit : Circle.exp (θ p)=Circle.exp (θ 0) := by
      rw [← hphase _ hb,← hphase _ ha,hψp]
    have hinc := positive_angle_period_increment hp hm hhit
    have hrange : Circle.exp '' Icc (θ 0) (θ 0+2*Real.pi)=univ := by
      rw [Circle.periodic_exp.image_Icc Real.two_pi_pos,Circle.exp_surjective.range_eq]
    obtain ⟨a,ha',he⟩ := (show (1:Circle)∈Circle.exp '' Icc (θ 0) (θ 0+2*Real.pi) by rw [hrange]; trivial)
    obtain ⟨t,ht,htθ⟩ := intermediate_value_Icc hp.le hθ.continuousOn
      (show a∈Icc (θ 0) (θ p) from ⟨ha'.1,ha'.2.trans hinc⟩)
    exact ⟨label t,⟨t,⟨ht,by
      change direction (realCoordinate 2 (ψ t))=1
      rw [hphase t ht,htθ,he]⟩,rfl⟩⟩
  have hfield : ContDiff ℝ 1 (physicalField 2 24 1 T S (epsilonQ:ℝ)) :=
    polynomialField_contDiff _ _ _
  have hlaunch (v : ℝ) (s : ℝ) (hs : ψ s∈realLaunch 2 '' Ioi 0) (he : label s=v) :
      ψ s=realLaunch 2 (hReal v) := by
    obtain ⟨h,hh,hp'⟩ := hs
    have he' : realEnergy 2 (ψ s)=h := by rw [← hp',launch_energy 2 hh.le]
    have he'' : hReal v=h := by rw [← he,show label s=energyInput (realEnergy 2 (ψ s)) from rfl,hReal_energyInput,he']
    rw [he'',hp']
  have hmap : MapsTo (angularInputReturn lambdaStar) labels labels := by
    intro v hv
    obtain ⟨s,hs,he⟩ := (hlabel v).mp hv
    obtain ⟨time,g,htime,hstart,hend,hode,_,hpositive⟩ :=
      exists_positivePhysicalTurn (real_fixed_parameters ((hlabelBound v hv).trans width_lt_initialRadius))
    rw [perturbation_at_lambdaStar] at hode
    have hagree : EqOn g (fun t => ψ (s+t)) (Icc 0 time) := by
      apply isPreconnected_Icc.ode_eqOn_of_contDiffAt (V:=fun q => physicalField 2 24 1 T S (epsilonQ:ℝ) q.2)
        (t0:=0) (fun _ _ => (hfield.comp contDiff_snd).contDiffAt) ⟨le_rfl,htime.le⟩
      · rw [hstart,add_zero,hlaunch v s hs he]
      · exact hode
      · exact fun t _ => (shifted_curve hψ s t).hasDerivWithinAt
    have hfinish := hagree (show time∈Icc 0 time from ⟨htime.le,le_rfl⟩)
    have hfinish' : ψ (s+time)=realLaunch 2 (hReal (angularInputReturn lambdaStar v)) :=
      hfinish.symm.trans hend
    have hpositive' : 0 < hReal (angularInputReturn lambdaStar v) :=
      realAngularEnergy_pos (real_fixed_parameters ((hlabelBound v hv).trans width_lt_initialRadius))
        (2*Real.pi)
    refine (hlabel _).mpr ⟨s+time,⟨_,hpositive',hfinish'.symm⟩,?_⟩
    change energyInput (realEnergy 2 (ψ (s+time)))=_
    rw [hfinish',launch_energy 2 hpositive'.le,energyInput_hReal]
  obtain ⟨v,hv,hmin⟩ := hcompact.exists_isMinOn hnonempty
    (f := fun v => |v-u|) (continuous_id.sub continuous_const).abs.continuousOn
  have heq : v=u := by
    by_contra hn
    exact (fixed_return_strictly_closer hu (hlabelBound v hv).le hfix hn).not_ge
      (hmin (hmap hv))
  obtain ⟨s,hs,he⟩ := (hlabel u).mp (heq ▸ hv)
  have hstart : (fun t => ψ (s+t)) 0=γ 0 := by
    change ψ (s+0)=γ 0
    rw [add_zero,hlaunch u s hs he,hγ0,h0]
  have hagree : EqOn (fun t => ψ (s+t)) γ univ :=
    isPreconnected_univ.ode_eqOn_of_contDiffAt
      (V:=fun p => physicalField 2 24 1 T S (epsilonQ:ℝ) p.2)
      (fun _ _ => (hfield.comp contDiff_snd).contDiffAt) (mem_univ 0) hstart
      (fun t _ => (shifted_curve hψ s t).hasDerivWithinAt)
      (fun t _ => (hγ t).hasDerivWithinAt)
  have heq' : (fun t => ψ (s+t))=γ := funext fun t => hagree (mem_univ t)
  calc
    range ψ = range (fun t => ψ (s+t)) := ((add_left_surjective s).range_comp ψ).symm
    _ = range γ := by rw [heq']

/-- The fixed degree-24 field has a nonconstant periodic solution with
least positive period, a positive attracting first-return multiplier,
and an isolated orbit image. The section fixed point is unique on the
literal closed bracket. -/
theorem fixed24_isolated_attracting_cycle :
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
  obtain ⟨u,hu,hfix,_,_,huniq⟩ := fixed_angularInputReturn_unique
  have hp := real_fixed_parameters (hu.trans width_lt_initialRadius)
  obtain ⟨τ,f,hτ,h0,hend,hsol,havoid,hpos⟩ := exists_positivePhysicalTurn hp
  rw [perturbation_at_lambdaStar] at hsol hpos
  have hclose : f τ=f 0 := by rw [hend,hfix,h0]
  obtain ⟨γ,hper,hagree,hode,himage⟩ := exists_periodicExtension_of_within hτ hsol hclose
  have hγ0 := hagree (show (0:ℝ)∈Icc 0 τ from ⟨le_rfl,hτ.le⟩)
  have hstart : f 0∈realLaunch 2 '' Ioi 0 := by
    have hstate : realAngularState lambdaStar u 0=u := by simp [realAngularState,angularSolution_start hp]
    exact ⟨hReal u,(hstate ▸ realAngularEnergy_pos hp 0),h0.symm⟩
  have hno (t : ℝ) (ht : t∈Ioo 0 τ) : γ t≠γ 0 := by
    intro he
    apply havoid t ht
    rw [← hagree (Ioo_subset_Icc_self ht),he,hγ0]
    exact hstart
  have hm := fixedEnergyReturn_multiplier hu.le
  refine ⟨u,hu,(actual_fixed_energy_return (hu.trans width_lt_initialRadius)).trans (congrArg hReal hfix),
    hm.1,hm.2,?_,fun v hv => fixedEnergyReturn_attracts_bracket hu hfix hv,τ,γ,hτ,hode,hγ0.trans h0,⟨τ/2,0,hno _ ⟨by linarith,by linarith⟩⟩,
    ⟨⟨hτ,hper⟩,?_⟩,?_⟩
  · intro v hv h
    exact huniq v hv (hReal_strictMono.injective
      ((actual_fixed_energy_return (hv.trans_lt width_lt_initialRadius)).symm.trans h))
  · intro p hp
    by_contra! h
    exact hno p ⟨hp.1,h⟩ (by simpa only [zero_add] using hp.2 0)
  · exact isolated_fixedPhysicalTurn hu hτ hfix h0 hclose havoid hpos hode hγ0 himage

end Finite24
end SingleResidueQuartic
