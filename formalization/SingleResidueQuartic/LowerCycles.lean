module

public import SingleResidueQuartic.LowerReturnResidue
public import SingleResidueQuartic.ClosedFlight
public import PlanarDynamics.NestTransport
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Ring

/-!
# Simultaneous actual hyperbolic return cycles

Simple zeros of the already proved actual first variation continue by the
analytic divided displacement. Each branch has a true first-return
flight in its own annular band, and the positive angular speed gives a
radial Jordan curve in the global sheared chart. The center lies in the
unique bounded complementary component of every curve.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open Set Filter Function PlanarDynamics Bornology
open scoped Topology ContDiff

namespace ShearedReturnGerm

variable {b D : ℕ} {μ : ℂ} {T S : PlanePolynomial} {J : Set ℝ} {h : ℝ}

/-- Compact control of the *whole* perturbed flight, on an arbitrary
open energy neighborhood of the reference oval. -/
theorem eventually_energy_mem (R : ShearedReturnGerm b D μ T S J h) {U : Set ℝ}
    (hU : IsOpen U) (hh : h ∈ U) :
    ∀ᶠ q in 𝓝 ((0:ℝ),h), ∀ t ∈ Icc 0 (R.time q), realEnergy b (R.tube.flow (q,t)) ∈ U := by
  let p : ℝ × ℝ := (0,h)
  let a := fun z : (ℝ × ℝ) × ℝ => R.tube.flow (z.1,z.2*R.time z.1)
  have H : ∀ᶠ q in 𝓝 p, ∀ u ∈ Icc (0:ℝ) 1, realEnergy b (a (q,u)) ∈ U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have ht : u*R.period ∈ Icc 0 R.period :=
      ⟨mul_nonneg hu.1 R.period_pos.le,mul_le_of_le_one_left R.period_pos.le hu.2⟩
    have heq : realEnergy b (a (p,u))=h := by
      change realEnergy b (R.tube.flow (p,u*R.time p))=h
      rw [show R.time p=R.period from R.time_base]
      exact R.base_level _ ht
    have hco : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => (z.1,z.2*R.time z.1)) (p,u) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul
        (R.time_analytic.continuousAt.comp (f:=Prod.fst) (x:=(p,u)) continuousAt_fst))
    have hca : ContinuousAt a (p,u) := by
      apply ContinuousAt.comp (f:=fun z : (ℝ × ℝ) × ℝ => (z.1,z.2*R.time z.1)) (x:=(p,u)) _ hco
      change ContinuousAt R.tube.flow (p,u*R.time p)
      rw [show R.time p=R.period from R.time_base]
      exact (R.tube.regular _ ht).continuousAt
    have hmem : (realEnergy b ∘ a) (p,u) ∈ U := by
      change realEnergy b (a (p,u)) ∈ U
      rwa [heq]
    exact ((continuous_realEnergy b).continuousAt.comp hca).eventually (hU.mem_nhds hmem)
  filter_upwards [H,R.actual] with q hq hact
  intro t ht
  have hp := hact.first.positive
  have hm := hq (t/(R.time q)) ⟨div_nonneg ht.1 hp.le,(div_le_one hp).mpr ht.2⟩
  simpa only [a,div_mul_cancel₀ _ hp.ne'] using hm

end ShearedReturnGerm

/-- A hyperbolic fixed point of the actual transverse return, retaining
its one-turn solution and genuine local return map. The multiplier is
positive and nonunit, not a multiplier assigned to a residue zero. -/
structure ShearedHyperbolicCycle (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (J : Set ℝ)
    (ε h : ℝ) where
  flow : (ℝ × ℝ) × ℝ → ℝ × ℝ
  time : ℝ
  turn : ShearedTurnAt b D μ T S J flow (ε,h) time
  label : h ∈ J
  fixed : shearedReturn b D μ T S J (ε,h)=h
  return_analytic : AnalyticAt ℝ (fun u => shearedReturn b D μ T S J (ε,u)) h
  nearby_actual : ∀ᶠ u in 𝓝 h, IsEnergyFirstReturn (physicalField b D μ T S)
    (realLaunch b) (realLaunch b '' J) (realEnergy b) (ε,u) (shearedReturn b D μ T S J (ε,u))
  positive_multiplier : 0 < deriv (fun u => shearedReturn b D μ T S J (ε,u)) h
  nonunit_multiplier : deriv (fun u => shearedReturn b D μ T S J (ε,u)) h ≠ 1

namespace ShearedHyperbolicCycle

variable {b D : ℕ} {μ : ℂ} {T S : PlanePolynomial} {J : Set ℝ} {ε h : ℝ}
    (C : ShearedHyperbolicCycle b D μ T S J ε h)

def path : ℝ → ℝ × ℝ := fun t => C.flow ((ε,h),t)

def image : Set (ℝ × ℝ) := C.path '' Icc 0 C.time

theorem closed (hJ : J ⊆ Ioi 0) : C.path C.time=C.path 0 := by
  obtain ⟨u,hu,he⟩ := C.turn.first.ends
  have hfield : ContDiff ℝ 1 (physicalField b D μ T S ε) :=
    polynomialField_contDiff (physicalFieldX b D μ T S) (physicalFieldY b D μ T S) ε
  have hr := C.turn.first.return_eq hfield (realEnergy b)
  change shearedReturn b D μ T S J (ε,h)=realEnergy b (C.path C.time) at hr
  have hval : u=h := (launch_energy b (hJ hu).le).symm.trans
    ((congrArg (realEnergy b) he).trans (hr.symm.trans C.fixed))
  change C.flow ((ε,h),C.time)=C.flow ((ε,h),0)
  rw [← he,hval,C.turn.first.initial]

include C in
theorem isolated_fixed_point :
    ∀ᶠ u in 𝓝 h, shearedReturn b D μ T S J (ε,u)=u → u=h := by
  let f := fun u => shearedReturn b D μ T S J (ε,u)-u
  have hf : AnalyticAt ℝ f h := C.return_analytic.fun_sub analyticAt_id
  have hd : deriv f h ≠ 0 := by
    have H : HasDerivAt f (deriv (fun u => shearedReturn b D μ T S J (ε,u)) h-1) h :=
      C.return_analytic.differentiableAt.hasDerivAt.sub (hasDerivAt_id h)
    rw [H.deriv]
    exact sub_ne_zero.mpr C.nonunit_multiplier
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with hz | hnz
  · have heq : f =ᶠ[𝓝 h] (fun _ => 0) := hz
    exact (hd (heq.deriv_eq.trans (by simp))).elim
  · obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnz
    filter_upwards [hU] with u hu hfix
    by_contra hne
    exact hsub ⟨hu,hne⟩ (sub_eq_zero.mpr hfix)

/-- A global nonconstant solution of the same physical polynomial field;
its image is exactly the first-turn image and its least period is the
actual first hit time. -/
theorem periodic_solution (hJ : J ⊆ Ioi 0) :
    ∃ γ : ℝ → ℝ × ℝ, IsIntegralCurve γ (fun _ => physicalField b D μ T S ε) ∧
      EqOn γ C.path (Icc 0 C.time) ∧ range γ=C.image ∧
      (∃ t s, γ t ≠ γ s) ∧ IsLeast {p : ℝ | 0<p ∧ Periodic γ p} C.time := by
  obtain ⟨γ,per,agree,ode,img⟩ := exists_periodicExtension C.turn.first.positive
    (fun t ht => C.turn.first.hasDerivAt ht) (C.closed hJ)
  have hp := C.turn.first.positive
  have no_early (t : ℝ) (ht : t ∈ Ioo 0 C.time) : γ t ≠ γ 0 := by
    intro eq
    have h0 := agree ⟨le_rfl,hp.le⟩
    have ht' := agree (Ioo_subset_Icc_self ht)
    have hsame : C.flow ((ε,h),t)=C.flow ((ε,h),0) := ht'.symm.trans (eq.trans h0)
    exact C.turn.first.avoids t ht (hsame.symm ▸ C.turn.first.starts)
  refine ⟨γ,ode,agree,img,⟨C.time/2,0,no_early _ ⟨by linarith,by linarith⟩⟩,
    ⟨⟨hp,per⟩,?_⟩⟩
  intro p hp'
  by_contra! hlt
  exact no_early p ⟨hp'.1,hlt⟩ (by simpa using hp'.2 0)

/-- The actual cycle is a positive radial graph in the global sheared
plane chart; no convexity or circularity of the perturbed orbit is assumed. -/
theorem radial_graph (hJ : J ⊆ Ioi 0) :
    ∃ R : C(Circle,ℝ), (∀ u, 0<R u) ∧ (shearChart b) '' C.image=radialGraph R := by
  obtain ⟨θ,hθ,hm,hfull,hphase⟩ := C.turn.lifted_angle hJ
  let γ := fun t => realCoordinate b (C.path t)
  have hγ : ContinuousOn γ (Icc 0 C.time) := by
    have h : Continuous (realCoordinate b) := by
      change Continuous ((shearChart b) : (ℝ × ℝ) → ℂ)
      exact (shearChart b).continuous
    exact h.comp_continuousOn' C.turn.first.solves.continuousOn
  have hnon (t : ℝ) (ht : t ∈ Icc 0 C.time) : γ t ≠ 0 := by
    intro he
    have he' := realCoordinate_normSq b (C.path t)
    change realCoordinate b (C.path t)=0 at he
    rw [he,Complex.normSq_zero] at he'
    exact (hJ (C.turn.band t ht)).ne' he'.symm
  have hloop : γ C.time=γ 0 := congrArg (realCoordinate b) (C.closed hJ)
  obtain ⟨r,hr,himage⟩ := radialGraph_of_one_turn C.turn.first.positive hγ hnon hloop
    hθ.continuousOn hm (fun t ht => (hphase t ht).1) hfull
  refine ⟨r,hr,?_⟩
  rw [image,Set.image_image]
  exact himage

end ShearedHyperbolicCycle

/-- Owner's Waterdrop charted radial nesting argument, transported to
the actual global shear chart of §5. -/
theorem charted_radial_oneNest {ι X : Type*} [MetricSpace X] [ProperSpace X]
    (e : X ≃ₜ ℂ) {c : X} (hc : e c=0) {K : ι→Set X} {r : ι→C(Circle,ℝ)}
    (pos : ∀ i u, 0<r i u) (graph : ∀ i, e '' K i=radialGraph (r i))
    (apart : ∀ i j, i≠j → Disjoint (K i) (K j)) : OneNest c K := by
  have sets (i : ι) : K i=e ⁻¹' radialGraph (r i) := by rw [← graph,e.preimage_image]
  have inside (i : ι) : e c∈radialInterior (r i) := hc ▸ zero_mem_radialInterior (pos i)
  have component (i : ι) : e ⁻¹' radialInterior (r i)=connectedComponentIn (K i)ᶜ c := by
    rw [sets]
    exact charted_radialInterior_eq_component e (pos i) (inside i)
  refine ⟨apart,?_,?_⟩
  · intro i
    have off : c∉K i := by
      rw [sets]
      change e c∉radialGraph _
      rw [hc,mem_radialGraph_iff (pos i),norm_zero]
      exact (pos _ _).ne
    have bounded (x : X) (hx : x∉K i) : IsBounded (connectedComponentIn (K i)ᶜ x) ↔ e x∈radialInterior (r i) := by
      rw [sets i] at hx ⊢
      exact charted_radial_bounded_component_iff e (pos i) hx
    refine ⟨mem_connectedComponentIn off,(bounded _ off).2 (inside i),?_⟩
    intro x hx
    rw [← component]
    exact bounded x hx
  · intro i j hij
    rw [← component,← component]
    apply charted_strict_nest_of_disjoint_radialGraphs e (pos i) (pos j)
    rw [← graph,← graph]
    exact Set.disjoint_image_of_injective e.injective (apart i j hij)

set_option maxHeartbeats 700000 in
/-- Every finite selection of simple zeros of the *actual* first
variation is realized simultaneously by genuine hyperbolic return
fixed points in the interior of K. The associated periodic orbit
images have a common unique bounded-interior nest. -/
theorem finite_simple_variations_realize {ι : Type*} [Fintype ι] {b D : ℕ} {μ : ℂ}
    {T S : PlanePolynomial} {J K : Set ℝ} (hAnn : RegularAnnulus b S J) (hKJ : K ⊆ J)
    (hdegree : ∀ e, (physicalFieldX b D μ T S e).totalDegree ≤ D ∧
      (physicalFieldY b D μ T S e).totalDegree ≤ D)
    {v : ι → ℝ} (hinj : Injective v)
    (hz : ∀ i, v i∈interior K ∧ firstVariation (shearedReturn b D μ T S J) (v i)=0 ∧
      deriv (firstVariation (shearedReturn b D μ T S J)) (v i)≠0) :
    ∃ g : ι → ℝ → ℝ, (∀ i, g i 0=v i ∧ AnalyticAt ℝ (g i) 0) ∧
      ∀ᶠ e in 𝓝[>] (0:ℝ), Injective (fun i => g i e) ∧
        (∀ i, g i e∈interior K) ∧
        ∃ C : ∀ i, ShearedHyperbolicCycle b D μ T S J e (g i e),
          OneNest ((shearChart b).symm 0) (fun i => (C i).image) := by
  classical
  let ret := shearedReturn b D μ T S J
  let N := normalizedReturnDisplacement ret
  have hj (i : ι) : v i∈J := hKJ (interior_subset (hz i).1)
  let R (i : ι) := Classical.choice (exists_shearedReturnGerm hAnn hdegree (hj i))
  have hb (i : ι) := (R i).return_germ hAnn (hj i)
  have hbase (h : ℝ) (hu : h∈J) : ret (0,h)=h := by
    obtain ⟨A⟩ := exists_shearedReturnGerm hAnn hdegree hu
    exact (A.return_germ hAnn hu).2.2
  have ha (i : ι) : AnalyticAt ℝ N (0,v i) := analyticAt_normalizedReturnDisplacement (hb i).1
  have hNzero : (fun h => N (0,h))=firstVariation ret := funext (normalizedReturnDisplacement_zero ret)
  have hzeros (i : ι) : v i∈interior K ∧ N (0,v i)=0 ∧ deriv (fun h => N (0,h)) (v i)≠0 := by
    refine ⟨(hz i).1,(normalizedReturnDisplacement_zero ret (v i)).trans (hz i).2.1,?_⟩
    rw [hNzero]
    exact (hz i).2.2
  obtain ⟨g,hg,hgood⟩ := finite_simple_zeros_persist hinj ha hzeros
  obtain ⟨U,hU,hdisj⟩ := (Set.finite_range v).t2_separation
  have hnear (i : ι) : Tendsto (fun e => (e,g i e)) (𝓝 0) (𝓝 (0,v i)) := by
    rw [← (hg i).1]
    exact continuousAt_id.prodMk (hg i).2.continuousAt
  have hlocal (i : ι) : ∀ᶠ e in 𝓝 (0:ℝ),
      AnalyticAt ℝ ret (e,g i e) ∧ AnalyticAt ℝ N (e,g i e) ∧
      0<1+e*deriv (fun u => N (e,u)) (g i e) ∧
      (∀ᶠ p in 𝓝 (e,g i e), ShearedTurnAt b D μ T S J (R i).tube.flow p ((R i).time p)) ∧
      (∀ t ∈ Icc 0 ((R i).time (e,g i e)),
        realEnergy b ((R i).tube.flow ((e,g i e),t))∈U (v i)) := by
    have hslopes := (continuousAt_input_deriv ((ha i).contDiffAt)).tendsto.comp (hnear i)
    have horient : Tendsto (fun e : ℝ => 1+e*deriv (fun u => N (e,u)) (g i e)) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_id.mul hslopes)
    exact ((hnear i).eventually (hb i).1.eventually_analyticAt).and
      (((hnear i).eventually (ha i).eventually_analyticAt).and
      ((horient.eventually (lt_mem_nhds zero_lt_one)).and
      (((hnear i).eventually (R i).actual.eventually_nhds).and
      ((hnear i).eventually ((R i).eventually_energy_mem (hU (v i)).2 (hU (v i)).1)))))
  refine ⟨g,hg,?_⟩
  filter_upwards [hgood.filter_mono nhdsWithin_le_nhds,
    (eventually_all.mpr hlocal).filter_mono nhdsWithin_le_nhds,
    (show ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e from self_mem_nhdsWithin)] with e he hl hep
  refine ⟨he.1,fun i => (he.2 i).1,?_⟩
  have exactCycles (i : ι) : ∃ C : ShearedHyperbolicCycle b D μ T S J e (g i e),
      C.flow=(R i).tube.flow ∧ C.time=(R i).time (e,g i e) := by
    have hmem := hKJ (interior_subset (he.2 i).1)
    obtain ⟨hret,hN,hpos,hact,hband⟩ := hl i
    have hfix : ret (e,g i e)=g i e := by
      rw [return_eq_energy_add_mul_normalizedDisplacement (hbase _ hmem)]
      change g i e+e*N (e,g i e)=g i e
      rw [(he.2 i).2.1,mul_zero,add_zero]
    have hp : Tendsto (fun h : ℝ => (e,h)) (𝓝 (g i e)) (𝓝 (e,g i e)) :=
      continuousAt_const.prodMk continuousAt_id
    have hra : AnalyticAt ℝ (fun u => ret (e,u)) (g i e) :=
      hret.fun_comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hNa : AnalyticAt ℝ (fun u => N (e,u)) (g i e) :=
      hN.fun_comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hgerm : (fun u => ret (e,u)) =ᶠ[𝓝 (g i e)] fun u => u+e*N (e,u) :=
      Filter.Eventually.mono (hAnn.open_set.mem_nhds hmem)
        (fun u hu => return_eq_energy_add_mul_normalizedDisplacement (hbase u hu))
    have hder := ((hasDerivAt_id (g i e)).add (hNa.differentiableAt.hasDerivAt.const_mul e)).congr_of_eventuallyEq hgerm
    have hd : deriv (fun u => ret (e,u)) (g i e)=1+e*deriv (fun u => N (e,u)) (g i e) := hder.deriv
    have hactual : ∀ᶠ u in 𝓝 (g i e), IsEnergyFirstReturn (physicalField b D μ T S)
        (realLaunch b) (realLaunch b '' J) (realEnergy b) (e,u) (ret (e,u)) := by
      filter_upwards [hp.eventually hact] with u hu
      have hfield : ContDiff ℝ 1 (physicalField b D μ T S e) :=
        polynomialField_contDiff (physicalFieldX b D μ T S) (physicalFieldY b D μ T S) e
      have heq : ret (e,u)=realEnergy b ((R i).tube.flow ((e,u),(R i).time (e,u))) :=
        hu.first.return_eq hfield (realEnergy b)
      rw [heq]
      exact hu.first.isFirstReturn
    refine ⟨⟨(R i).tube.flow,(R i).time (e,g i e),hact.self_of_nhds,hmem,hfix,hra,hactual,?_,?_⟩,
      rfl,rfl⟩
    · exact hd ▸ hpos
    · rw [hd]
      intro heq
      exact mul_ne_zero hep.ne' (he.2 i).2.2 (by linarith)
  choose C hC using exactCycles
  choose r hr hgraph using fun i => (C i).radial_graph hAnn.positive
  refine ⟨C,charted_radial_oneNest (shearChart b) ((shearChart b).apply_symm_apply 0) hr hgraph ?_⟩
  intro i j hij
  apply disjoint_left.mpr
  intro x xi xj
  obtain ⟨t,ht,hxt⟩ := xi
  obtain ⟨s,hs,hxs⟩ := xj
  have hbi := (hl i).2.2.2.2 t (by rw [← (hC i).2]; exact ht)
  have hbj := (hl j).2.2.2.2 s (by rw [← (hC j).2]; exact hs)
  have hi : realEnergy b x∈U (v i) := by
    rw [← hxt,ShearedHyperbolicCycle.path,(hC i).1]
    exact hbi
  have hj' : realEnergy b x∈U (v j) := by
    rw [← hxs,ShearedHyperbolicCycle.path,(hC j).1]
    exact hbj
  exact disjoint_left.mp (hdisj (mem_range_self i) (mem_range_self j) (hinj.ne hij)) hi hj'

end SingleResidueQuartic.Lower
