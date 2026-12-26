module

public import SingleResidueQuartic.LowerCycles
import TauCeti.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Ambient isolation of the hyperbolic closed flights. A neighborhood of
a cycle can be cut along the positive ray outside the isolating interval
of its actual return. Any periodic orbit lying in this neighborhood has
a nonempty compact set of section labels. The true, strictly increasing
return permutes that set, so its least label must be a fixed point.
This supplies isolation among periodic orbit images, in addition to
the nonunit transverse multiplier. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open Set Filter Function PlanarDynamics
open scoped Topology ContDiff

theorem positive_angle_lift_of_solution {b D : ℕ} {μ : ℂ} {T S : PlanePolynomial}
    {e τ : ℝ} {ψ : ℝ → ℝ × ℝ} (hτ : 0<τ)
    (hψ : IsIntegralCurve ψ (fun _ => physicalField b D μ T S e))
    (hE : ∀ t∈Icc 0 τ, 0<realEnergy b (ψ t))
    (hK : ∀ t∈Icc 0 τ, 0<angularK b D μ T S e (ψ t)) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMonoOn θ (Icc 0 τ) ∧
      ∀ t∈Icc 0 τ, direction (realCoordinate b (ψ t))=Circle.exp (θ t) := by
  have hc : Continuous ψ := continuous_iff_continuousAt.mpr fun t => (hψ t).continuousAt
  have hd : (deriv ψ)=fun t => physicalField b D μ T S e (ψ t) := funext fun t => (hψ t).deriv
  have hC : ContDiff ℝ 1 ψ := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hψ t).differentiableAt,by rw [hd]; exact (polynomialField_contDiff _ _ e).continuous.comp hc⟩
  let γ := fun t => realCoordinate b (ψ t)
  have hγ (t : ℝ) (ht : t∈Icc 0 τ) : ContDiffAt ℝ 1 γ t :=
    ((analyticAt_realCoordinate b (ψ t)).contDiffAt.of_le (show (1:ℕ∞ω)≤ω from le_top)).comp t hC.contDiffAt
  have hnon (t : ℝ) (ht : t∈Icc 0 τ) : γ t≠0 := by
    intro he
    change realCoordinate b (ψ t)=0 at he
    have hn := realCoordinate_normSq b (ψ t)
    rw [he,Complex.normSq_zero] at hn
    exact (hE t ht).ne' hn.symm
  obtain ⟨θ,hθ,hphase,hderiv⟩ := compact_flight_angle hτ.le hγ hnon
  have hm : StrictMonoOn θ (Icc 0 τ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hθ.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    have ht' := Ioo_subset_Icc_self ht
    have hD : HasDerivAt γ (flatVelocity b D μ T S e (ψ t)) t := hasDerivAt_realCoordinate (hψ t)
    rw [(hderiv t ht').deriv,← PlanarDynamics.angularVelocity_eq,hD.deriv,
      show γ t=realCoordinate b (ψ t) from rfl,Lower.angularVelocity_eq b D μ T S e _ (hE t ht')]
    exact mul_pos (by norm_num) (hK t ht')
  exact ⟨θ,hθ,hm,hphase⟩

theorem positive_angle_period_increment {θ : ℝ → ℝ} {τ : ℝ} (hτ : 0<τ)
    (hm : StrictMonoOn θ (Icc 0 τ)) (heq : Circle.exp (θ τ)=Circle.exp (θ 0)) :
    θ 0+2*Real.pi≤θ τ := by
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp heq
  have hinc := hm ⟨le_rfl,hτ.le⟩ ⟨hτ.le,le_rfl⟩ hτ
  have hpos : (0:ℝ)<(k:ℝ)*(2*Real.pi) := by linarith
  have hkpos : (0:ℤ)<k := by
    exact_mod_cast (pos_of_mul_pos_left hpos Real.two_pi_pos.le)
  have hkge : (1:ℝ)≤(k:ℝ) := by exact_mod_cast (show (1:ℤ)≤k by omega)
  linarith [mul_le_mul_of_nonneg_right hkge Real.two_pi_pos.le]

private theorem shifted_solution {V : (ℝ × ℝ) → ℝ × ℝ} {ψ : ℝ → ℝ × ℝ}
    (h : IsIntegralCurve ψ (fun _ => V)) (s : ℝ) :
    IsIntegralCurve (fun t => ψ (s+t)) (fun _ => V) := by
  intro t
  have hd := (h (s+t)).scomp (h:=fun t => s+t) t ((hasDerivAt_id t).const_add s)
  simpa only [Function.comp_def,id_eq,one_smul] using hd

namespace ShearedHyperbolicCycle

variable {b D : ℕ} {μ : ℂ} {T S : PlanePolynomial} {J : Set ℝ} {e h : ℝ}

set_option maxHeartbeats 900000 in
/-- The actual nonunit-return periodic orbit is isolated from every other
periodic orbit lying wholly in an open neighborhood of its image. -/
theorem isolated_periodic_image (C : ShearedHyperbolicCycle b D μ T S J e h)
    (hAnn : RegularAnnulus b S J) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ C.image⊆U ∧
      ∀ (ψ : ℝ → ℝ × ℝ) (τ : ℝ), 0<τ → Periodic ψ τ →
        IsIntegralCurve ψ (fun _ => physicalField b D μ T S e) →
        range ψ⊆U → range ψ=C.image := by
  let P := fun u => shearedReturn b D μ T S J (e,u)
  have hP : ContDiffAt ℝ 1 P h := C.return_analytic.contDiffAt.of_le le_top
  have hder : ContinuousAt (deriv P) h := (hP.derivWithin (m:=0) (by norm_num)).continuousAt
  have hnear : ∀ᶠ u in 𝓝 h, 0<deriv P u ∧ DifferentiableAt ℝ P u ∧ u∈J ∧
      (P u=u → u=h) ∧ IsEnergyFirstReturn (physicalField b D μ T S) (realLaunch b)
        (realLaunch b '' J) (realEnergy b) (e,u) (P u) :=
    (hder.eventually (lt_mem_nhds C.positive_multiplier)).and
      ((C.return_analytic.eventually_analyticAt.mono fun _ hu => hu.differentiableAt).and
      ((show ∀ᶠ u in 𝓝 h, u∈J from hAnn.open_set.mem_nhds C.label).and
      (C.isolated_fixed_point.and C.nearby_actual)))
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let B := Ioo (h-δ) (h+δ)
  have hB : IsOpen B := isOpen_Ioo
  have hhB : h∈B := ⟨by linarith,by linarith⟩
  have hdata (u : ℝ) (hu : u∈B) := hball (y:=u)
    (by rw [Real.dist_eq,abs_lt]; exact ⟨by linarith [hu.1],by linarith [hu.2]⟩)
  have hmono : StrictMonoOn P B := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun u hu => (hdata u hu).2.1.continuousAt.continuousWithinAt)
    intro u hu
    exact (hdata u (interior_subset hu)).1
  let dir := fun x : ℝ × ℝ => direction (realCoordinate b x)
  let U := {x : ℝ × ℝ | realEnergy b x∈J ∧ 0<angularK b D μ T S e x ∧ (dir x≠1 ∨ realEnergy b x∈B)}
  have hnon (x : ℝ × ℝ) (hx : realEnergy b x∈J) : realCoordinate b x≠0 := by
    intro hz
    have heq := realCoordinate_normSq b x
    rw [hz,Complex.normSq_zero] at heq
    exact (hAnn.positive hx).ne' heq.symm
  have hdirAt (x : ℝ × ℝ) (hx : realEnergy b x∈J) : ContinuousAt dir x :=
    (continuousAt_direction (hz:=hnon x hx)).comp (analyticAt_realCoordinate b x).continuousAt
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hE : ContinuousAt (realEnergy b) x := (continuous_realEnergy b).continuousAt
    have hK := (continuousAt_angularK b D μ T S (e,x) (hAnn.positive hx.1)).comp
      (f:=fun q : ℝ × ℝ => (e,q)) (x:=x) (continuousAt_const.prodMk continuousAt_id)
    have hA := hE.eventually (hAnn.open_set.mem_nhds hx.1)
    have hP := hK.eventually (lt_mem_nhds hx.2.1)
    rcases hx.2.2 with hd | hb
    · have h := (hdirAt x hx.1).eventually_ne hd
      exact (hA.and (hP.and h)).mono fun _ hh => ⟨hh.1,hh.2.1,Or.inl hh.2.2⟩
    · have h := hE.eventually (hB.mem_nhds hb)
      exact (hA.and (hP.and h)).mono fun _ hh => ⟨hh.1,hh.2.1,Or.inr hh.2.2⟩
  have hCsub : C.image⊆U := by
    rintro x ⟨t,ht,rfl⟩
    have hE := C.turn.band t ht
    have hK := C.turn.angular_pos t ht
    refine ⟨hE,hK,?_⟩
    by_cases hd : dir (C.path t)=1
    · right
      have hm := ShearedTurnAt.section_of_direction hAnn.positive hE hd
      have heq : t=0 ∨ t=C.time := by
        rcases ht.1.eq_or_lt with heq | hp
        · exact Or.inl heq.symm
        rcases ht.2.lt_or_eq with hl | heq
        · exact (C.turn.first.avoids t ⟨hp,hl⟩ hm).elim
        · exact Or.inr heq
      rcases heq with rfl | htime
      · change realEnergy b (C.flow ((e,h),0))∈B
        rw [C.turn.first.initial,launch_energy b (hAnn.positive C.label).le]
        exact hhB
      · rw [htime,C.closed hAnn.positive]
        change realEnergy b (C.flow ((e,h),0))∈B
        rw [C.turn.first.initial,launch_energy b (hAnn.positive C.label).le]
        exact hhB
    · exact Or.inl hd
  refine ⟨U,hU,hCsub,?_⟩
  intro ψ τ hτ per hψ hsub
  have hprops (t : ℝ) : ψ t∈U := hsub (mem_range_self t)
  have hband (t : ℝ) : realEnergy b (ψ t)∈J := (hprops t).1
  have hK (t : ℝ) : 0<angularK b D μ T S e (ψ t) := (hprops t).2.1
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun t => (hψ t).continuousAt
  have hdir : Continuous (dir ∘ ψ) := continuous_iff_continuousAt.mpr fun t =>
    (hdirAt _ (hband t)).comp hψc.continuousAt
  let times := Icc 0 τ ∩ (dir ∘ ψ) ⁻¹' {1}
  let labels := (realEnergy b ∘ ψ) '' times
  have hcompact : IsCompact labels :=
    (isCompact_Icc.inter_right (isClosed_singleton.preimage hdir)).image ((continuous_realEnergy b).comp hψc)
  have hper := per 0
  have hψT : ψ τ=ψ 0 := by simpa only [zero_add] using hper
  have hlabel (u : ℝ) : u∈labels ↔ ∃ t : ℝ, ψ t∈realLaunch b '' J ∧ realEnergy b (ψ t)=u := by
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,ShearedTurnAt.section_of_direction hAnn.positive (hband t) ht.2,rfl⟩
    · rintro ⟨t,ht,he⟩
      have him : ψ t∈ψ '' Icc 0 τ := by
        rw [show ψ '' Icc 0 τ=range ψ by simpa only [zero_add] using per.image_Icc hτ 0]
        exact mem_range_self t
      obtain ⟨s,hs,heq⟩ := him
      refine ⟨s,⟨hs,?_⟩,?_⟩
      · change dir (ψ s)=1
        rw [heq]
        exact ShearedTurnAt.direction_section hAnn.positive ht
      · change realEnergy b (ψ s)=u
        rw [heq,he]
  have hlabelsB (u : ℝ) (hu : u∈labels) : u∈B := by
    obtain ⟨t,ht,he⟩ := (hlabel u).mp hu
    have hdir := ShearedTurnAt.direction_section hAnn.positive ht
    have hm := (hprops t).2.2
    exact he ▸ (hm.resolve_left (fun hn => hn hdir))
  have hnonempty : labels.Nonempty := by
    obtain ⟨θ,hθ,hm,hphase⟩ := positive_angle_lift_of_solution hτ hψ
      (fun t _ => hAnn.positive (hband t)) (fun t _ => hK t)
    have h0 : (0:ℝ)∈Icc 0 τ := ⟨le_rfl,hτ.le⟩
    have hT : τ∈Icc 0 τ := ⟨hτ.le,le_rfl⟩
    have hhit : Circle.exp (θ τ)=Circle.exp (θ 0) := by rw [← hphase _ hT,← hphase _ h0,hψT]
    have hinc := positive_angle_period_increment hτ hm hhit
    have hrange : Circle.exp '' Icc (θ 0) (θ 0+2*Real.pi)=univ := by
      rw [Circle.periodic_exp.image_Icc Real.two_pi_pos,Circle.exp_surjective.range_eq]
    obtain ⟨a,ha,he⟩ := (show (1:Circle)∈Circle.exp '' Icc (θ 0) (θ 0+2*Real.pi) by rw [hrange]; trivial)
    obtain ⟨t,ht,htθ⟩ := intermediate_value_Icc hτ.le hθ.continuousOn
      (show a∈Icc (θ 0) (θ τ) from ⟨ha.1,ha.2.trans hinc⟩)
    refine ⟨realEnergy b (ψ t),(hlabel _).mpr ⟨t,?_,rfl⟩⟩
    exact ShearedTurnAt.section_of_direction hAnn.positive (hband t) ((hphase t ht).trans (htθ ▸ he))
  have hfield : ContDiff ℝ 1 (physicalField b D μ T S e) :=
    polynomialField_contDiff _ _ _
  have first_actual (u : ℝ) (hu : u∈labels) : IsEnergyFirstReturn (physicalField b D μ T S)
      (realLaunch b) (realLaunch b '' J) (realEnergy b) (e,u) (P u) := (hdata u (hlabelsB u hu)).2.2.2.2
  have hmap : MapsTo P labels labels := by
    intro u hu
    obtain ⟨s,hs,hε⟩ := (hlabel u).mp hu
    obtain ⟨v,hv,hpoint⟩ := hs
    have heq : v=u := (launch_energy b (hAnn.positive hv).le).symm.trans
      ((congrArg (realEnergy b) hpoint).trans hε)
    obtain ⟨time,γ,htime,hstart,_,hsol,hend,_,hvalue⟩ := first_actual u hu
    have hagree : EqOn γ (fun t => ψ (s+t)) (Icc 0 time) := by
      apply isPreconnected_Icc.ode_eqOn_of_contDiffAt (V:=fun p => physicalField b D μ T S e p.2)
        (t0:=0) (fun _ _ => (hfield.comp contDiff_snd).contDiffAt) ⟨le_rfl,htime.le⟩
      · rw [hstart,add_zero,← hpoint,heq]
      · exact hsol
      · exact fun t _ => (shifted_solution hψ s t).hasDerivWithinAt
    have hfinish : γ time=ψ (s+time) := hagree ⟨htime.le,le_rfl⟩
    exact (hlabel _).mpr ⟨s+time,hfinish ▸ hend,(congrArg (realEnergy b) hfinish).symm.trans hvalue⟩
  have hsurj : ∀ u∈labels, ∃ v∈labels, P v=u := by
    intro u hu
    obtain ⟨s,hs,he⟩ := (hlabel u).mp hu
    let ψ' := fun t => ψ (s-τ+t)
    have ho : IsIntegralCurve ψ' (fun _ => physicalField b D μ T S e) := shifted_solution hψ (s-τ)
    have finish : ψ' τ=ψ s := by simp [ψ']
    have start : ψ' 0=ψ s := by
      rw [show ψ' 0=ψ (s-τ) by simp [ψ']]
      exact per.sub_eq s
    obtain ⟨θ,hθ,hm,hphase⟩ := positive_angle_lift_of_solution (ψ:=ψ') hτ ho
      (fun t _ => hAnn.positive (hband _)) (fun t _ => hK _)
    have h0 : (0:ℝ)∈Icc 0 τ := ⟨le_rfl,hτ.le⟩
    have hT : τ∈Icc 0 τ := ⟨hτ.le,le_rfl⟩
    have hhit : Circle.exp (θ τ)=Circle.exp (θ 0) := by rw [← hphase _ hT,← hphase _ h0,finish,start]
    have hinc := positive_angle_period_increment hτ hm hhit
    obtain ⟨t,ht,htθ⟩ := intermediate_value_Icc hτ.le hθ.continuousOn
      (show θ τ-2*Real.pi∈Icc (θ 0) (θ τ) from ⟨by linarith,by linarith [Real.pi_pos]⟩)
    have htlt : t<τ := by
      apply ht.2.lt_of_ne
      intro eq
      rw [eq] at htθ
      linarith [Real.pi_pos]
    have hds : direction (realCoordinate b (ψ' t))=1 := by
      rw [hphase t ht,htθ,show θ τ-2*Real.pi=θ τ+ -(2*Real.pi) by ring,Circle.periodic_exp.neg _,
        ← hphase _ hT,finish]
      exact ShearedTurnAt.direction_section hAnn.positive hs
    have hsect : ψ' t∈realLaunch b '' J := ShearedTurnAt.section_of_direction hAnn.positive (hband (s-τ+t)) hds
    let v := realEnergy b (ψ' t)
    have hv : v∈labels := (hlabel _).mpr ⟨s-τ+t,hsect,rfl⟩
    have hlaunch : ψ' t=realLaunch b v := by
      obtain ⟨w,hw,heq⟩ := hsect
      have hwv : w=v := (launch_energy b (hAnn.positive hw).le).symm.trans (congrArg (realEnergy b) heq)
      rw [← heq,hwv]
    let γ := fun r => ψ' (t+r)
    have hfirst : IsEnergyFirstReturn (physicalField b D μ T S) (realLaunch b) (realLaunch b '' J)
        (realEnergy b) (e,v) u := by
      refine ⟨τ-t,γ,sub_pos.mpr htlt,by simpa [γ] using hlaunch,by simpa [γ] using hsect,
        fun x hx => (shifted_solution ho t x).hasDerivWithinAt,?_,?_,?_⟩
      · simpa only [γ,add_sub_cancel] using finish ▸ hs
      · intro r hr hcut
        have hr' : t+r∈Ioo t τ := ⟨by linarith [hr.1],by linarith [hr.2]⟩
        have hr'' : t+r∈Icc 0 τ := ⟨ht.1.trans hr'.1.le,hr'.2.le⟩
        have hlow := hm ht hr'' hr'.1
        have hhi := hm hr'' hT hr'.2
        have hsθ : θ (t+r)∈Ico (θ t) (θ τ) := ⟨hlow.le,hhi⟩
        have htθ' : θ t∈Ico (θ t) (θ τ) := ⟨le_rfl,by linarith [htθ,Real.pi_pos]⟩
        have eq : Circle.exp (θ (t+r))=Circle.exp (θ t) := by
          rw [← hphase _ hr'',← hphase _ ht,hds]
          exact ShearedTurnAt.direction_section hAnn.positive hcut
        exact hlow.ne' (Circle.exp_injOn_Ico (by linarith [htθ]) hsθ htθ' eq)
      · change realEnergy b (ψ' (t+(τ-t)))=u
        rw [show t+(τ-t)=τ by ring,finish,he]
    exact ⟨v,hv,hfirst.actualEnergyReturn_eq hfield⟩
  obtain ⟨u,hmin⟩ := hcompact.exists_isLeast hnonempty
  have hu := hmin.1
  obtain ⟨v,hv,heq⟩ := hsurj u hu
  have fixed : P u=u := le_antisymm
    ((hmono.monotoneOn (hlabelsB u hu) (hlabelsB v hv) (hmin.2 hv)).trans_eq heq)
    (hmin.2 (hmap hu))
  have uh := (hdata u (hlabelsB u hu)).2.2.2.1 fixed
  obtain ⟨s,hs,hε⟩ := (hlabel u).mp hu
  obtain ⟨w,hw,hpoint⟩ := hs
  have hw' : w=h := (launch_energy b (hAnn.positive hw).le).symm.trans
    ((congrArg (realEnergy b) hpoint).trans (hε.trans uh))
  obtain ⟨γ,hγ,hagree,himage,_,_⟩ := C.periodic_solution hAnn.positive
  have hstart : (fun t => ψ (s+t)) 0=γ 0 := by
    change ψ (s+0)=γ 0
    have hγ0 : γ 0=C.path 0 := hagree ⟨le_rfl,C.turn.first.positive.le⟩
    rw [add_zero,← hpoint,hw',hγ0]
    exact C.turn.first.initial.symm
  have eq : EqOn (fun t => ψ (s+t)) γ univ :=
    isPreconnected_univ.ode_eqOn_of_contDiffAt (V:=fun p => physicalField b D μ T S e p.2)
      (fun _ _ => (hfield.comp contDiff_snd).contDiffAt) (mem_univ 0) hstart
      (fun t _ => (shifted_solution hψ s t).hasDerivWithinAt)
      (fun t _ => (hγ t).hasDerivWithinAt)
  have heq : (fun t => ψ (s+t))=γ := funext fun t => eq (mem_univ t)
  calc
    range ψ = range (fun t => ψ (s+t)) := ((add_left_surjective s).range_comp ψ).symm
    _ = C.image := heq ▸ himage

/-- The positive-ray section is transverse to the physical vector field
at the cycle's launch, not merely a set of possible return labels. -/
theorem section_transverse (C : ShearedHyperbolicCycle b D μ T S J e h)
    (hAnn : RegularAnnulus b S J) :
    0<deriv (fun t => flatVReal b (C.path t)) 0 := by
  let q := C.path 0
  have ht : (0:ℝ)∈Icc 0 C.time := ⟨le_rfl,C.turn.first.positive.le⟩
  have hx : realEnergy b q∈J ∧ flatVReal b q=0 ∧ 0<q.1 :=
    (mem_realSection_iff hAnn.positive q).mp C.turn.first.starts
  have hE := hAnn.positive hx.1
  have hK : 0<angularK b D μ T S e q := C.turn.angular_pos _ ht
  have hv := Lower.angularVelocity_eq b D μ T S e q hE
  rw [Complex.div_im,realCoordinate_normSq] at hv
  change (flatVelocity b D μ T S e q).im*q.1/realEnergy b q -
    (flatVelocity b D μ T S e q).re*flatVReal b q/realEnergy b q = _ at hv
  rw [hx.2.1,mul_zero,zero_div,sub_zero] at hv
  have hm := (div_eq_iff hE.ne').mp hv
  have hprod : 0<(flatVelocity b D μ T S e q).im*q.1 := by
    rw [hm]
    exact mul_pos (mul_pos (by norm_num) hK) hE
  have hpos := pos_of_mul_pos_left hprod hx.2.2.le
  have hZ : HasDerivAt (fun t => realCoordinate b (C.path t)) (flatVelocity b D μ T S e q) 0 :=
    hasDerivAt_realCoordinate (C.turn.first.hasDerivAt ht)
  have hV : HasDerivAt (fun t => flatVReal b (C.path t)) (flatVelocity b D μ T S e q).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hZ
  rw [hV.deriv]
  exact hpos

/-- Complete periodic-orbit and ambient isolation readout for the same
actual hyperbolic-return witness. -/
def IsActualLimitCycle (C : ShearedHyperbolicCycle b D μ T S J e h) : Prop :=
    (∃ γ : ℝ → ℝ × ℝ, IsIntegralCurve γ (fun _ => physicalField b D μ T S e) ∧
      EqOn γ C.path (Icc 0 C.time) ∧ range γ=C.image ∧
      (∃ t s, γ t≠γ s) ∧ IsLeast {p : ℝ | 0<p ∧ Periodic γ p} C.time) ∧
    (∃ U : Set (ℝ × ℝ), IsOpen U ∧ C.image⊆U ∧
      ∀ (ψ : ℝ → ℝ × ℝ) (τ : ℝ), 0<τ → Periodic ψ τ →
        IsIntegralCurve ψ (fun _ => physicalField b D μ T S e) →
        range ψ⊆U → range ψ=C.image) ∧
    0<deriv (fun t => flatVReal b (C.path t)) 0

theorem isActualLimitCycle (C : ShearedHyperbolicCycle b D μ T S J e h)
    (hAnn : RegularAnnulus b S J) : C.IsActualLimitCycle :=
  ⟨C.periodic_solution hAnn.positive,C.isolated_periodic_image hAnn,C.section_transverse hAnn⟩

end ShearedHyperbolicCycle
end SingleResidueQuartic.Lower
