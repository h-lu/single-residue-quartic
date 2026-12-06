module

public import SingleResidueQuartic.LowerReferenceFlight
public import SingleResidueQuartic.ReturnFlightIntegral
public import SingleResidueQuartic.ReturnDisplacement
public import Probe.AngularLift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Actual one-turn returns and the physical first variation of §5

The reference circle is traversed by the positive physical-time clock.
R04 gives an analytic flight of the actual polynomial vector field, and
the retained transverse hit time gives its first return, not a prescribed
displacement. The angular speed remains positive along these perturbed
flights; the lifted angle advances by exactly 2π. Integrating the exact
energy derivative along the same flight gives the first variation.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open Filter Set PlanarDynamics
open scoped Topology ContDiff

theorem analyticAt_realEnergy (b : ℕ) (q : ℝ × ℝ) : AnalyticAt ℝ (realEnergy b) q := by
  rw [← realEnergy_eq]
  exact analyticAt_polynomialEnergy _ _

theorem continuous_realEnergy (b : ℕ) : Continuous (realEnergy b) :=
  continuous_iff_continuousAt.mpr fun q => (analyticAt_realEnergy b q).continuousAt

theorem analyticAt_realCoordinate (b : ℕ) (q : ℝ × ℝ) :
    AnalyticAt ℝ (realCoordinate b) q := by
  have h : evalPhysical (shearedCoordinate b) = realCoordinate b :=
    funext (realCoordinate_eq b)
  rw [← h]
  exact analyticAt_evalPhysical _ _

theorem analyticAt_flatVReal (b : ℕ) (q : ℝ × ℝ) :
    AnalyticAt ℝ (flatVReal b) q :=
  analyticAt_snd.fun_sub (analyticAt_fst.pow b)

theorem continuousAt_angularK (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial)
    (q : ℝ × (ℝ × ℝ)) (hq : 0 < realEnergy b q.2) :
    ContinuousAt (fun p : ℝ × (ℝ × ℝ) => angularK b D μ T S p.1 p.2) q := by
  have hz : Continuous (realCoordinate b) :=
    continuous_iff_continuousAt.mpr fun q => (analyticAt_realCoordinate b q).continuousAt
  have hS := continuous_evalPhysical S
  have hT := continuous_evalPhysical T
  have hW : Continuous (weightedProduct μ T S) := by unfold weightedProduct; fun_prop
  have hE := continuous_realEnergy b
  have hB := continuous_speedFactor S
  have hc : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => 2*realEnergy b p.2) q := by fun_prop
  have hn : (fun p : ℝ × (ℝ × ℝ) => 2*realEnergy b p.2) q ≠ 0 := by positivity
  unfold angularK
  exact ((hB.continuousAt.comp continuousAt_snd).sub
    ((by fun_prop : ContinuousAt (fun p : ℝ × (ℝ × ℝ) =>
      p.1*(weightedProduct μ T S p.2*realCoordinate b p.2).im) q).div hc hn)).add
      ((by fun_prop : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => p.1^2*p.2.1^(D+1)) q).div hc hn)

/-- A positive-energy annulus on which the denominator has no real zero. -/
structure RegularAnnulus (b : ℕ) (S : PlanePolynomial) (J : Set ℝ) : Prop where
  open_set : IsOpen J
  positive : J ⊆ Ioi 0
  denominator : ∀ q, realEnergy b q ∈ J → evalPhysical S q ≠ 0

theorem RegularAnnulus.nonzero_on_level {b : ℕ} {S : PlanePolynomial} {J : Set ℝ}
    (A : RegularAnnulus b S J) {h : ℝ} (hh : h ∈ J) (q : ℝ × ℝ)
    (hq : realEnergy b q = h) : evalPhysical S q ≠ 0 :=
  A.denominator q (hq.symm ▸ hh)

theorem mem_realSection_iff {b : ℕ} {J : Set ℝ} (hJ : J ⊆ Ioi 0) (q : ℝ × ℝ) :
    q ∈ realLaunch b '' J ↔ realEnergy b q ∈ J ∧ flatVReal b q = 0 ∧ 0 < q.1 := by
  constructor
  · rintro ⟨h,hh,rfl⟩
    exact ⟨by rwa [launch_energy b (hJ hh).le],launch_flatV b h,Real.sqrt_pos.mpr (hJ hh)⟩
  · rintro ⟨he,hv,hx⟩
    refine ⟨realEnergy b q,he,?_⟩
    have hH : realEnergy b q = q.1^2 := by simp [realEnergy,hv]
    have hy : q.2=q.1^b := sub_eq_zero.mp hv
    rw [hH,realLaunch,Real.sqrt_sq hx.le]
    exact Prod.ext rfl hy.symm

theorem section_chart {b : ℕ} {J : Set ℝ} (hJ : IsOpen J) (hp : J ⊆ Ioi 0) {h : ℝ} (hh : h ∈ J) :
    ∀ᶠ q in 𝓝 (realLaunch b h), q ∈ realLaunch b '' J ↔ flatVReal b q = 0 := by
  have href := launch_energy b (hp hh).le
  have H := (continuous_realEnergy b).continuousAt.eventually (hJ.mem_nhds (href.symm ▸ hh))
  have hx := continuous_fst.continuousAt.eventually
    (lt_mem_nhds (show 0 < (realLaunch b h).1 from Real.sqrt_pos.mpr (hp hh)))
  filter_upwards [H,hx] with q hq hqx
  change realEnergy b q ∈ J at hq
  rw [mem_realSection_iff hp]
  simp [hq,hqx]

def shearedReturn (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (J : Set ℝ) : ℝ × ℝ → ℝ :=
  actualEnergyReturn (physicalField b D μ T S) (realLaunch b) (realLaunch b '' J) (realEnergy b)

/-- The §5 angular integrand, in the physical, unperturbed oval parametrization. -/
def angularVariation (b : ℕ) (μ : ℂ) (T S : PlanePolynomial) (h : ℝ) : ℝ :=
  ∫ θ in 0..2*Real.pi, (μ*evalPhysical T (anglePoint b h θ)*realCoordinate b (anglePoint b h θ) /
    evalPhysical S (anglePoint b h θ)).re

/-- The actual first turn, with the whole flight in the regular annulus and
positive angular speed, not just an endpoint near the initial oval. -/
structure ShearedTurnAt (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (J : Set ℝ)
    (φ : (ℝ × ℝ) × ℝ → ℝ × ℝ) (q : ℝ × ℝ) (τ : ℝ) : Prop where
  first : ActualTurnAt (physicalField b D μ T S) (realLaunch b) (realLaunch b '' J) φ q τ
  band : ∀ t ∈ Icc 0 τ, realEnergy b (φ (q,t)) ∈ J
  angular_pos : ∀ t ∈ Icc 0 τ, 0 < angularK b D μ T S q.1 (φ (q,t))

namespace ShearedTurnAt

variable {b D : ℕ} {μ : ℂ} {T S : PlanePolynomial} {J : Set ℝ}
    {φ : (ℝ × ℝ) × ℝ → ℝ × ℝ} {q : ℝ × ℝ} {τ : ℝ}


set_option maxHeartbeats 800000 in
theorem energy_displacement (R : ShearedTurnAt b D μ T S J φ q τ) (hJ : J ⊆ Ioi 0) (hq : q.2 ∈ J) :
    shearedReturn b D μ T S J q = q.2+q.1*(∫ t in 0..τ, energyRate b D μ T S q.1 (φ (q,t))) := by
  let f := fun t : ℝ => realEnergy b (φ (q,t))
  let g := fun t : ℝ => energyRate b D μ T S q.1 (φ (q,t))
  have hd (t : ℝ) (ht : t ∈ Icc 0 τ) : HasDerivAt f (q.1*g t) t :=
    hasDerivAt_energy_of_field (b:=b) (D:=D) (μ:=μ) (T:=T) (S:=S)
      (e:=q.1) (γ:=fun t => φ (q,t)) (R.first.hasDerivAt ht)
  have harg : ContinuousOn (fun t : ℝ => (q.1,φ (q,t))) (Icc 0 τ) :=
    continuousOn_const.prodMk R.first.solves.continuousOn
  have hc : ContinuousOn g (Icc 0 τ) :=
    (continuous_energyRate b D μ T S).comp_continuousOn (f:=fun t : ℝ => (q.1,φ (q,t))) harg
  have hd' (t : ℝ) (ht : t ∈ uIcc 0 τ) : HasDerivAt f (q.1*g t) t :=
    hd t (uIcc_of_le R.first.positive.le ▸ ht)
  have hint : IntervalIntegrable (fun t => q.1*g t) MeasureTheory.volume 0 τ :=
    (continuousOn_const.mul hc).intervalIntegrable_of_Icc R.first.positive.le
  have h : (∫ t in 0..τ,q.1*g t) = f τ-f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hint
  have hf0 : f 0=q.2 := (congrArg (realEnergy b) R.first.initial).trans (launch_energy b (hJ hq).le)
  rw [intervalIntegral.integral_const_mul,hf0] at h
  have hfield : ContDiff ℝ 1 (physicalField b D μ T S q.1) :=
    polynomialField_contDiff (physicalFieldX b D μ T S) (physicalFieldY b D μ T S) q.1
  have hr := R.first.return_eq hfield (realEnergy b)
  change shearedReturn b D μ T S J q=f τ at hr
  calc
    _ = f τ := hr
    _ = q.2+q.1*(∫ t in 0..τ,g t) := by
      rw [h]
      ring

theorem direction_section (hJ : J ⊆ Ioi 0) {x : ℝ × ℝ} (hx : x ∈ realLaunch b '' J) :
    direction (realCoordinate b x) = 1 := by
  obtain ⟨h,hh,rfl⟩ := hx
  have hZ : realCoordinate b (realLaunch b h) = Real.sqrt h • ((1 : Circle) : ℂ) := by
    apply Complex.ext <;> simp [realCoordinate,realLaunch,flatVReal]
  rw [hZ,direction_pos_smul _ (Real.sqrt_pos.mpr (hJ hh)),direction_circle]

theorem section_of_direction (hJ : J ⊆ Ioi 0) {x : ℝ × ℝ} (hx : realEnergy b x ∈ J)
    (hr : direction (realCoordinate b x) = 1) :
    x ∈ realLaunch b '' J := by
  rw [mem_realSection_iff hJ]
  refine ⟨hx,?_⟩
  have h := norm_smul_direction (realCoordinate b x)
  rw [hr] at h
  have hp : ‖realCoordinate b x‖ > 0 := by
    apply norm_pos_iff.mpr
    intro hn
    have hE := realCoordinate_normSq b x
    rw [hn,Complex.normSq_zero] at hE
    exact (hJ hx).ne' hE.symm
  have hi := congrArg Complex.im h
  have hre := congrArg Complex.re h
  have hre' : ‖realCoordinate b x‖ = x.1 := by
    simpa [realCoordinate] using hre
  exact ⟨by simpa [realCoordinate] using hi.symm,hre' ▸ hp⟩

/-- Lift the actual flight angle. A positive angular speed and the actual
first-ray hit, not merely equality of endpoint energies, force precisely
one counterclockwise turn. -/
theorem lifted_angle (R : ShearedTurnAt b D μ T S J φ q τ) (hJ : J ⊆ Ioi 0) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMonoOn θ (Icc 0 τ) ∧
      θ τ = θ 0+2*Real.pi ∧ ∀ t ∈ Icc 0 τ,
        direction (realCoordinate b (φ (q,t))) = Circle.exp (θ t) ∧
        HasDerivAt θ (2*angularK b D μ T S q.1 (φ (q,t))) t := by
  let γ := fun t => realCoordinate b (φ (q,t))
  have hC (t : ℝ) (ht : t ∈ Icc 0 τ) : ContDiffAt ℝ 1 γ t := by
    have ha := (R.first.regular t ht).fun_comp_of_eq (analyticAt_const.prod analyticAt_id) (by rfl)
    exact ((analyticAt_realCoordinate b _).comp ha).contDiffAt.of_le le_top
  have hnon (t : ℝ) (ht : t ∈ Icc 0 τ) : γ t ≠ 0 := by
    intro hn
    have hE := realCoordinate_normSq b (φ (q,t))
    change realCoordinate b (φ (q,t))=0 at hn
    rw [hn,Complex.normSq_zero] at hE
    exact (hJ (R.band t ht)).ne' hE.symm
  obtain ⟨θ,hθ,hphase,hderiv⟩ := compact_flight_angle R.first.positive.le hC hnon
  have hd (t : ℝ) (ht : t ∈ Icc 0 τ) : HasDerivAt θ (2*angularK b D μ T S q.1 (φ (q,t))) t := by
    have hg : HasDerivAt γ (flatVelocity b D μ T S q.1 (φ (q,t))) t :=
      hasDerivAt_realCoordinate (R.first.hasDerivAt ht)
    have h := hderiv t ht
    rw [← PlanarDynamics.angularVelocity_eq,hg.deriv,
      show γ t=realCoordinate b (φ (q,t)) from rfl,
      Lower.angularVelocity_eq b D μ T S q.1 _ (hJ (R.band t ht))] at h
    exact h
  have hm : StrictMonoOn θ (Icc 0 τ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hθ.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd _ (Ioo_subset_Icc_self ht)).deriv]
    exact mul_pos (by norm_num) (R.angular_pos _ (Ioo_subset_Icc_self ht))
  have hstart := direction_section hJ R.first.starts
  have hfinish := direction_section hJ R.first.ends
  have hf : Circle.exp (θ τ) = Circle.exp (θ 0) := by
    rw [← hphase τ ⟨R.first.positive.le,le_rfl⟩,← hphase 0 ⟨le_rfl,R.first.positive.le⟩]
    exact hfinish.trans hstart.symm
  have hav (t : ℝ) (ht : t ∈ Ioo 0 τ) : Circle.exp (θ t) ≠ Circle.exp (θ 0) := by
    intro eq
    rw [← hphase t (Ioo_subset_Icc_self ht),← hphase 0 ⟨le_rfl,R.first.positive.le⟩] at eq
    exact R.first.avoids t ht (section_of_direction hJ (R.band _ (Ioo_subset_Icc_self ht)) (eq.trans hstart))
  exact ⟨θ,hθ,hm,angle_increment_of_first_ray_return R.first.positive hθ.continuousOn hm hf hav,
    fun t ht => ⟨hphase t ht,hd t ht⟩⟩

/-- The actual radial energy derivative divided by the actual angular
derivative is exactly (5.2). -/
theorem energy_per_angle (R : ShearedTurnAt b D μ T S J φ q τ) {θ : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc 0 τ)
    (hθ : HasDerivAt θ (2*angularK b D μ T S q.1 (φ (q,t))) t) :
    deriv (fun s => realEnergy b (φ (q,s))) t / deriv θ t =
      q.1*((weightedProduct μ T S (φ (q,t))*realCoordinate b (φ (q,t))).re +
        q.1*(φ (q,t)).1^D*flatVReal b (φ (q,t))) / angularK b D μ T S q.1 (φ (q,t)) := by
  rw [(hasDerivAt_energy_of_field (R.first.hasDerivAt ht)).deriv,hθ.deriv,energyRate]
  field_simp [(R.angular_pos t ht).ne']

end ShearedTurnAt

/-- All data for one local true-return computation. The reference integral
is computed from the actual physical-time reference solution. -/
structure ShearedReturnGerm (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (J : Set ℝ) (h : ℝ) where
  period : ℝ
  tube : AnalyticFlightTube (physicalField b D μ T S) (realLaunch b) (0,h) period
  period_pos : 0 < period
  time : ℝ × ℝ → ℝ
  time_base : time (0,h) = period
  time_analytic : AnalyticAt ℝ time (0,h)
  closed : tube.flow ((0,h),period)=realLaunch b h
  base_level : ∀ t ∈ Icc 0 period, realEnergy b (tube.flow ((0,h),t))=h
  actual : ∀ᶠ q in 𝓝 ((0:ℝ),h), ShearedTurnAt b D μ T S J tube.flow q (time q)
  integral_base : turnIntegral (energyRate b D μ T S) tube.flow time (0,h) =
    angularVariation b μ T S h

set_option maxHeartbeats 700000 in
theorem exists_shearedReturnGerm {b D : ℕ} {μ : ℂ} {T S : PlanePolynomial} {J : Set ℝ}
    (hAnn : RegularAnnulus b S J) (hdegree : ∀ e, (physicalFieldX b D μ T S e).totalDegree ≤ D ∧
      (physicalFieldY b D μ T S e).totalDegree ≤ D) {h : ℝ} (hh : h ∈ J) :
    Nonempty (ShearedReturnGerm b D μ T S J h) := by
  let p : ℝ × ℝ := (0,h)
  have hp : 0 < h := hAnn.positive hh
  have hs := hAnn.nonzero_on_level hh
  let O := referenceOrbit b D μ T S hp hs
  obtain ⟨A,hA⟩ := exists_polynomial_analyticFlightTube (fun e => (hdegree e).1) (fun e => (hdegree e).2)
    (fun d => (physicalField_coeff_analytic b D μ T S d).1) (fun d => (physicalField_coeff_analytic b D μ T S d).2)
    O.period_pos.le (lt_add_of_pos_right O.period zero_lt_one)
    (analyticAt_realLaunch b hp) O.path O.start (fun t _ => (O.solves t).hasDerivWithinAt)
  change AnalyticFlightTube (physicalField b D μ T S) (realLaunch b) (0,h) O.period at A
  have hAgree (t : ℝ) (ht : t ∈ Icc 0 (O.period+1)) : A.flow (p,t)=O.path t := hA ht
  have hsub : Icc 0 O.period ⊆ Icc 0 (O.period+1) := Icc_subset_Icc_right (by linarith)
  have hclose : A.flow (p,O.period)=realLaunch b h :=
    (hA (hsub ⟨O.period_pos.le,le_rfl⟩)).trans O.closed
  have hstart : ∀ᶠ u in 𝓝 h, realLaunch b u ∈ realLaunch b '' J :=
    Filter.Eventually.mono (hAnn.open_set.mem_nhds hh) (fun u hu => mem_image_of_mem _ hu)
  have hchart := section_chart (b:=b) hAnn.open_set hAnn.positive hh
  have hav (t : ℝ) (ht : t ∈ Ioo 0 O.period) : A.flow (p,t) ∉ closure (realLaunch b '' J) := by
    rw [hAgree t (hsub (Ioo_subset_Icc_self ht))]
    have he := O.level _ (Ioo_subset_Icc_self ht)
    apply not_mem_closure_energySection (energy:=realEnergy b)
    · rw [he]
      exact (analyticAt_realLaunch b hp).continuousAt
    · exact (continuous_realEnergy b).continuousAt
    · exact fun u hu => launch_energy b (hAnn.positive hu).le
    · rw [he]
      exact (O.no_early_return _ ht).symm
  have hv (t : ℝ) (ht : t ∈ Icc 0 O.period) (hval : O.path t=realLaunch b h) :
      deriv (fun s => flatVReal b (A.flow (p,s))) t ≠ 0 := by
    have hd : HasDerivAt (fun s => A.flow (p,s)) (physicalField b D μ T S 0 (O.path t)) t := by
      have ha : AnalyticAt ℝ (fun s => A.flow (p,s)) t :=
        (A.regular t ht).fun_comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      have hu := uniqueDiffOn_Icc (by linarith [O.period_pos] : 0<O.period+1) t (hsub ht)
      have hd' := (O.solves t).hasDerivWithinAt.congr_of_mem (fun _ hs => hA hs) (hsub ht)
      exact ha.differentiableAt.hasDerivAt.congr_deriv
        ((ha.differentiableAt.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans (hd'.derivWithin hu))
    rw [hval] at hd
    have hZ := hasDerivAt_realCoordinate (b:=b) hd
    have hV := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hZ
    have hhV : deriv (fun s => flatVReal b (A.flow (p,s))) t =
        (physicalField b D μ T S 0 (realLaunch b h)).2 -
          shearSlope b (realLaunch b h)*(physicalField b D μ T S 0 (realLaunch b h)).1 := by
      have hpoint : A.flow (p,t)=realLaunch b h := (hAgree t (hsub ht)).trans hval
      have hv' : HasDerivAt (fun s => flatVReal b (A.flow (p,s)))
          ((physicalField b D μ T S 0 (realLaunch b h)).2 -
            shearSlope b (realLaunch b h)*(physicalField b D μ T S 0 (realLaunch b h)).1) t := by
        simpa only [realCoordinate,Complex.imCLM_apply,Function.comp_def,hpoint] using hV
      exact hv'.deriv
    rw [hhV]
    have hflat := (physicalField_flat b D μ T S 0 (realLaunch b h)).2
    rw [hflat]
    simp only [zero_mul,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
    exact (mul_pos (mul_pos (by norm_num) (Complex.normSq_pos.mpr (hs _ (launch_energy b hp.le)))) (Real.sqrt_pos.mpr hp)).ne'
  obtain ⟨τ,hτT,hτ,hact⟩ := exists_actualTurn_of_transverseFlight A O.period_pos hstart hclose hchart
    (analyticAt_flatVReal b _) (hv 0 ⟨le_rfl,O.period_pos.le⟩ O.start)
    (hv O.period ⟨O.period_pos.le,le_rfl⟩ O.closed) hav
  have hband : ∀ᶠ q in 𝓝 p, ∀ u ∈ Icc (0:ℝ) 1,
      realEnergy b (A.flow (q,u*τ q)) ∈ J ∧ 0 < angularK b D μ T S q.1 (A.flow (q,u*τ q)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have ht : u*O.period ∈ Icc 0 O.period :=
      ⟨mul_nonneg hu.1 O.period_pos.le,mul_le_of_le_one_left O.period_pos.le hu.2⟩
    let a := fun z : (ℝ × ℝ) × ℝ => A.flow (z.1,z.2*τ z.1)
    have hae : a (p,u)=O.path (u*O.period) := by
      dsimp [a,p]
      rw [hτT]
      exact hA (hsub ht)
    have hca : ContinuousAt a (p,u) := by
      have hco : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => (z.1,z.2*τ z.1)) (p,u) :=
        continuousAt_fst.prodMk (continuousAt_snd.mul
          (hτ.continuousAt.comp (f:=Prod.fst) (x:=(p,u)) continuousAt_fst))
      apply ContinuousAt.comp (f:=fun z : (ℝ × ℝ) × ℝ => (z.1,z.2*τ z.1)) (x:=(p,u)) _ hco
      change ContinuousAt A.flow (p,u*τ p)
      rw [show τ p=O.period from hτT]
      exact (A.regular _ ht).continuousAt
    have he : realEnergy b (a (p,u))=h := hae ▸ O.level _ ht
    have hK : 0 < angularK b D μ T S 0 (a (p,u)) := by
      rw [angularK_zero]
      exact Complex.normSq_pos.mpr (hs _ he)
    have harg : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => (z.1.1,a z)) (p,u) :=
      (continuousAt_fst.comp continuousAt_fst).prodMk hca
    have hk := (continuousAt_angularK b D μ T S (0,a (p,u)) (he.symm ▸ hp)).comp
      (f:=fun z : (ℝ × ℝ) × ℝ => (z.1.1,a z)) (x:=(p,u)) harg
    have he' : (realEnergy b ∘ a) (p,u) ∈ J := by
      change realEnergy b (a (p,u)) ∈ J
      rw [he]
      exact hh
    exact (((continuous_realEnergy b).continuousAt.comp hca).eventually
      (hAnn.open_set.mem_nhds he')).and (hk.eventually (lt_mem_nhds hK))
  refine ⟨⟨O.period,A,O.period_pos,τ,hτT,hτ,hclose,?_,?_,?_⟩⟩
  · intro t ht
    rw [hAgree t (hsub ht)]
    exact O.level t ht
  · filter_upwards [hact,hband] with q hq hqband
    have h (t : ℝ) (ht : t ∈ Icc 0 (τ q)) :=
      hqband (t/(τ q)) ⟨div_nonneg ht.1 hq.positive.le,(div_le_one hq.positive).mpr ht.2⟩
    have hab (t : ℝ) (ht : t ∈ Icc 0 (τ q)) :
        realEnergy b (A.flow (q,t)) ∈ J ∧ 0 < angularK b D μ T S q.1 (A.flow (q,t)) := by
      simpa only [div_mul_cancel₀ _ hq.positive.ne'] using h t ht
    exact ⟨hq,fun t ht => (hab t ht).1,fun t ht => (hab t ht).2⟩
  · rw [turnIntegral_eq_timeIntegral,hτT]
    refine Eq.trans ?_ (referenceOrbit_variation_integral b D μ T S hp hs)
    apply intervalIntegral.integral_congr
    intro t ht
    change energyRate b D μ T S 0 (A.flow (p,t)) = energyRate b D μ T S 0 (O.path t)
    rw [hAgree t (hsub (uIcc_of_le O.period_pos.le ▸ ht))]

namespace ShearedReturnGerm

variable {b D : ℕ} {μ : ℂ} {T S : PlanePolynomial} {J : Set ℝ} {h : ℝ}


theorem return_germ (R : ShearedReturnGerm b D μ T S J h) (hAnn : RegularAnnulus b S J) (hh : h ∈ J) :
    AnalyticAt ℝ (shearedReturn b D μ T S J) (0,h) ∧
    (∀ᶠ q in 𝓝 ((0:ℝ),h), IsEnergyFirstReturn (physicalField b D μ T S)
      (realLaunch b) (realLaunch b '' J) (realEnergy b) q (shearedReturn b D μ T S J q)) ∧
    shearedReturn b D μ T S J (0,h)=h := by
  let f := fun q : ℝ × ℝ => realEnergy b (R.tube.flow (q,R.time q))
  have hf : AnalyticAt ℝ f (0,h) :=
    ((analyticAt_realEnergy b _).comp (R.tube.regular R.period ⟨R.period_pos.le,le_rfl⟩)).fun_comp_of_eq
      (analyticAt_id.prod R.time_analytic) (by simp [R.time_base])
  have heq : f =ᶠ[𝓝 ((0:ℝ),h)] shearedReturn b D μ T S J :=
    R.actual.mono fun q hq => (hq.first.return_eq (polynomialField_contDiff _ _ _) (realEnergy b)).symm
  refine ⟨hf.congr heq, R.actual.mp (heq.mono (fun q he hq => he ▸ hq.first.isFirstReturn)),?_⟩
  rw [← heq.self_of_nhds]
  unfold f
  rw [R.time_base,R.closed,launch_energy b (hAnn.positive hh).le]

/-- The first variation of the actual return is the physical angular
integral, with exactly the energy coordinate and perturbation parameter
of §5. No assumed identity for the return is used. -/
theorem firstVariation_eq_integral (R : ShearedReturnGerm b D μ T S J h) (hAnn : RegularAnnulus b S J) (hh : h ∈ J) :
    firstVariation (shearedReturn b D μ T S J) h = angularVariation b μ T S h := by
  let ret := shearedReturn b D μ T S J
  let G := turnIntegral (energyRate b D μ T S) R.tube.flow R.time
  have hG : ContinuousAt G (0,h) := by
    apply continuousAt_turnIntegral (continuous_energyRate b D μ T S) R.time_analytic.continuousAt
    · rw [R.time_base]
      exact R.period_pos
    · rw [R.time_base]
      exact R.tube.regular
    · exact R.actual.mono fun _ hq => hq.first.regular
    · exact R.actual.mono fun _ hq => hq.first.positive
  have hdisp : ∀ᶠ q in 𝓝 ((0:ℝ),h), ret q=q.2+q.1*G q := by
    filter_upwards [R.actual,continuousAt_snd.eventually (hAnn.open_set.mem_nhds hh)] with q hq hmem
    exact (hq.energy_displacement hAnn.positive hmem).trans
      (by unfold G; rw [turnIntegral_eq_timeIntegral])
  have hr := R.return_germ hAnn hh
  let N := normalizedReturnDisplacement ret
  have hN := (analyticAt_normalizedReturnDisplacement hr.1).continuousAt
  have hGn : ContinuousAt (fun e : ℝ => G (e,h)) 0 :=
    hG.comp (f:=fun e : ℝ => (e,h)) (continuousAt_id.prodMk continuousAt_const)
  have hNn : ContinuousAt (fun e : ℝ => N (e,h)) 0 :=
    hN.comp (f:=fun e : ℝ => (e,h)) (continuousAt_id.prodMk continuousAt_const)
  have heq : (fun e : ℝ => N (e,h)) =ᶠ[𝓝[≠] (0:ℝ)] fun e => G (e,h) := by
    have ht : Tendsto (fun e : ℝ => (e,h)) (𝓝 0) (𝓝 ((0:ℝ),h)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [(ht.eventually hdisp).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with e he hen
    have hne : e ≠ 0 := hen
    change normalizedReturnDisplacement ret (e,h) = G (e,h)
    have hd := return_eq_energy_add_mul_normalizedDisplacement (e:=e) hr.2.2
    change ret (e,h)=h+e*N (e,h) at hd
    exact mul_left_cancel₀ hne (add_left_cancel (hd.symm.trans he))
  have hbase : N (0,h)=G (0,h) := tendsto_nhds_unique
    (hNn.tendsto.mono_left nhdsWithin_le_nhds)
    ((hGn.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)
  exact (normalizedReturnDisplacement_zero ret h).symm.trans (hbase.trans R.integral_base)

end ShearedReturnGerm

end SingleResidueQuartic.Lower
