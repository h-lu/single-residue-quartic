module

public import SingleResidueQuartic.ActualReturn
public import SingleResidueQuartic.LowerDiskTransfer
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! The time-bearing version of the R04 actual-return theorem. The
same transverse implicit function and compact first-hit exclusion are
used, but the return time and the actual analytic flight are retained,
so the first variation can be read from a physical time integral.
This extends the R04 interface without changing its existing proofs. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Set Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One actual positive return flight with ordinary analytic regularity
at each point of its closed time interval. -/
structure ActualTurnAt (V : ℝ → E → E) (launch : ℝ → E) (S : Set E)
    (φ : (ℝ × ℝ) × ℝ → E) (q : ℝ × ℝ) (T : ℝ) : Prop where
  positive : 0 < T
  initial : φ (q,0) = launch q.2
  starts : φ (q,0) ∈ S
  ends : φ (q,T) ∈ S
  avoids : ∀ t ∈ Ioo 0 T, φ (q,t) ∉ S
  solves : IsIntegralCurveOn (fun t => φ (q,t)) (fun _ => V q.1) (Icc 0 T)
  regular : ∀ t ∈ Icc 0 T, AnalyticAt ℝ φ (q,t)

theorem ActualTurnAt.isFirstReturn {V : ℝ → E → E} {launch : ℝ → E} {S : Set E}
    {φ : (ℝ × ℝ) × ℝ → E} {q : ℝ × ℝ} {T : ℝ} (h : ActualTurnAt V launch S φ q T)
    {energy : E → ℝ} :
    IsEnergyFirstReturn V launch S energy q (energy (φ (q,T))) :=
  ⟨T,fun t => φ (q,t),h.positive,h.initial,h.starts,h.solves,h.ends,h.avoids,rfl⟩

theorem ActualTurnAt.hasDerivAt {V : ℝ → E → E} {launch : ℝ → E} {S : Set E}
    {φ : (ℝ × ℝ) × ℝ → E} {q : ℝ × ℝ} {T : ℝ} (h : ActualTurnAt V launch S φ q T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => φ (q,s)) (V q.1 (φ (q,t))) t := by
  have ha : AnalyticAt ℝ (fun s => φ (q,s)) t :=
    (h.regular t ht).fun_comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hd := ha.differentiableAt.hasDerivAt
  have hu := uniqueDiffOn_Icc h.positive t ht
  exact hd.congr_deriv ((hd.hasDerivWithinAt.derivWithin hu).symm.trans
    ((h.solves t ht).derivWithin hu))

omit [NormedSpace ℝ E] in
/-- Compact exclusion of intermediate hits, with the two ends handled by
local uniqueness of the transverse section crossings. -/
private theorem eventually_avoids_before_hit_time {P : Type*} [TopologicalSpace P]
    {φ : P × ℝ → E} {p : P} {T : ℝ} {τ : P → ℝ} {S : Set E} (hT : 0 < T)
    (hτ : ContinuousAt τ p) (hbase : τ p = T)
    (hflight : ∀ t ∈ Ioo 0 T, ContinuousAt φ (p, t))
    (href : ∀ t ∈ Ioo 0 T, φ (p, t) ∉ closure S)
    (hleave : ∀ᶠ z : P × ℝ in 𝓝 (p, 0), φ z ∈ S → z.2 = 0)
    (harrive : ∀ᶠ z : P × ℝ in 𝓝 (p, T), φ z ∈ S → τ z.1 = z.2) :
    ∀ᶠ q in 𝓝 p, ∀ t ∈ Ioo 0 (τ q), φ (q, t) ∉ S := by
  have hpos : ∀ᶠ q in 𝓝 p, 0 < τ q := hτ.eventually (lt_mem_nhds (hbase ▸ hT))
  let scale : P × ℝ → P × ℝ := fun z => (z.1, z.2 * τ z.1)
  have hscale (u : ℝ) : Tendsto scale (𝓝 (p, u)) (𝓝 (p, u * T)) := by
    have h : ContinuousAt scale (p, u) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (hτ.comp continuousAt_fst))
    simpa only [scale, hbase] using h.tendsto
  have hall : ∀ᶠ q in 𝓝 p, ∀ u ∈ Icc (0 : ℝ) 1,
      u ∈ Ioo (0 : ℝ) 1 → φ (q, u * τ q) ∉ S := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    rcases hu.1.eq_or_lt with hu0 | hu0
    · subst u
      have h := hscale 0
      rw [zero_mul] at h
      filter_upwards [h hleave, continuousAt_fst.tendsto hpos] with z hz hq
      intro hz01 hzS
      exact (mul_pos hz01.1 hq).ne' (hz hzS)
    rcases hu.2.lt_or_eq with hu1 | hu1
    · have huT : u * T ∈ Ioo 0 T := ⟨mul_pos hu0 hT, mul_lt_of_lt_one_left hT hu1⟩
      have hnot : ∀ᶠ z : P × ℝ in 𝓝 (p, u * T), φ z ∈ (closure S)ᶜ :=
        (hflight _ huT).eventually (isClosed_closure.isOpen_compl.mem_nhds (href _ huT))
      filter_upwards [hscale u hnot] with z hz
      exact fun _ hmem => hz (subset_closure hmem)
    · subst u
      have h := hscale 1
      rw [one_mul] at h
      filter_upwards [h harrive, continuousAt_fst.tendsto hpos] with z hz hq
      intro hz01 hzS
      exact (mul_lt_of_lt_one_left hq hz01.2).ne' (hz hzS)
  filter_upwards [hall, hpos] with q hq hp
  intro t ht
  have hu : t / τ q ∈ Ioo 0 1 := ⟨div_pos ht.1 hp, (div_lt_one hp).2 ht.2⟩
  simpa only [div_mul_cancel₀ _ hp.ne'] using hq _ (Ioo_subset_Icc_self hu) hu

theorem exists_actualTurn_of_transverseFlight [CompleteSpace E] {V : ℝ → E → E} {launch : ℝ → E}
    {S : Set E} {height : E → ℝ} {p : ℝ × ℝ} {T : ℝ}
    (A : AnalyticFlightTube V launch p T) (hT : 0 < T)
    (hstart : ∀ᶠ h in 𝓝 p.2, launch h ∈ S) (hclose : A.flow (p, T) = launch p.2)
    (hchart : ∀ᶠ x in 𝓝 (launch p.2), x ∈ S ↔ height x = 0)
    (hheight : AnalyticAt ℝ height (launch p.2))
    (hdepart : deriv (fun t => height (A.flow (p, t))) 0 ≠ 0)
    (harrive : deriv (fun t => height (A.flow (p, t))) T ≠ 0)
    (href : ∀ t ∈ Ioo 0 T, A.flow (p, t) ∉ closure S) :
    ∃ τ : ℝ × ℝ → ℝ, τ p = T ∧ AnalyticAt ℝ τ p ∧
      ∀ᶠ q in 𝓝 p, ActualTurnAt V launch S A.flow q (τ q) := by
  let φ := A.flow
  let g : (ℝ × ℝ) × ℝ → ℝ := fun z => height (φ z)
  have hinit : φ (p, 0) = launch p.2 := A.solves.self_of_nhds.1
  have hclose' : φ (p, T) = launch p.2 := hclose
  have hS : ∀ᶠ q : ℝ × ℝ in 𝓝 p, φ (q, 0) ∈ S := by
    filter_upwards [A.solves, continuousAt_snd.tendsto hstart] with q hq hmem
    exact (show φ (q, 0) = launch q.2 from hq.1) ▸ hmem
  have ha0 := A.regular 0 ⟨le_rfl, hT.le⟩
  have haT := A.regular T ⟨hT.le, le_rfl⟩
  have hg0 : AnalyticAt ℝ g (p, 0) := hheight.fun_comp_of_eq ha0 hinit
  have hgT : AnalyticAt ℝ g (p, T) := hheight.fun_comp_of_eq haT hclose'
  have hz : height (launch p.2) = 0 := hchart.self_of_nhds.mp hstart.self_of_nhds
  obtain ⟨σ, _, _, _, hσ⟩ := exists_analyticAt_time_of_transverse hg0
    (show height (φ (p, 0)) = 0 by rw [hinit, hz]) hdepart
  obtain ⟨τ, hτT, hτ, hτzero, hτgraph⟩ := exists_analyticAt_time_of_transverse hgT
    (show height (φ (p, T)) = 0 by rw [hclose', hz]) harrive
  have near0 : ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 (p, 0), φ z ∈ S ↔ g z = 0 :=
    ha0.continuousAt.eventually (hinit.symm ▸ hchart)
  have nearT : ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 (p, T), φ z ∈ S ↔ g z = 0 :=
    haT.continuousAt.eventually (hclose.symm ▸ hchart)
  have hσ0 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, σ q = 0 := by
    have hfix : Tendsto (fun q : ℝ × ℝ => (q, (0 : ℝ))) (𝓝 p) (𝓝 (p, 0)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hfix (near0.and hσ), hS] with q hq hs
    exact hq.2.mp (hq.1.mp hs)
  have hleave : ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 (p, 0), φ z ∈ S → z.2 = 0 := by
    filter_upwards [near0, hσ, continuousAt_fst.tendsto hσ0] with z hnear hgraph hzero hmem
    exact (hgraph.mp (hnear.mp hmem)).symm.trans hzero
  have hterminal : ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 (p, T), φ z ∈ S → τ z.1 = z.2 :=
    (nearT.and hτgraph).mono fun _ hz' hs => hz'.2.mp (hz'.1.mp hs)
  have hτtend : Tendsto (fun q => (q, τ q)) (𝓝 p) (𝓝 (p, T)) := by
    simpa only [id_eq, hτT] using (continuousAt_id.prodMk hτ.continuousAt).tendsto
  have hτhit : ∀ᶠ q in 𝓝 p, φ (q, τ q) ∈ S := by
    filter_upwards [hτtend nearT, hτzero] with q hq hzero
    exact hq.mpr hzero
  have hτrange : ∀ᶠ q in 𝓝 p, τ q ∈ Ioo 0 (T + A.extension) :=
    hτ.continuousAt.eventually (isOpen_Ioo.mem_nhds (hτT.symm ▸ ⟨hT, lt_add_of_pos_right _ A.extension_pos⟩))
  have hfirst := eventually_avoids_before_hit_time hT hτ.continuousAt hτT
    (fun t ht => (A.regular t (Ioo_subset_Icc_self ht)).continuousAt) href hleave hterminal
  have hreg : ∀ᶠ q in 𝓝 p, ∀ u ∈ Icc (0:ℝ) 1,
      AnalyticAt ℝ φ (q,u*τ q) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    have hscale : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => (z.1,z.2*τ z.1)) (p,u) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (hτ.continuousAt.comp continuousAt_fst))
    have hbase : (fun z : (ℝ × ℝ) × ℝ => (z.1,z.2*τ z.1)) (p,u) = (p,u*T) := by
      simp [hτT]
    have ht : u*T ∈ Icc 0 T := ⟨mul_nonneg hu.1 hT.le,mul_le_of_le_one_left hT.le hu.2⟩
    exact hscale.eventually (hbase.symm ▸ (A.regular _ ht).eventually_analyticAt)
  refine ⟨τ,hτT,hτ,?_⟩
  filter_upwards [A.solves,hS,hτhit,hτrange,hfirst,hreg] with q hode hstart hhit htime havoid hreg
  have hsub : Icc 0 (τ q) ⊆ Icc 0 (T+A.extension) := Icc_subset_Icc_right htime.2.le
  refine ⟨htime.1,hode.1,hstart,hhit,havoid,hode.2.mono hsub,?_⟩
  intro t ht
  have hu : t/(τ q) ∈ Icc 0 1 := ⟨div_nonneg ht.1 htime.1.le,(div_le_one htime.1).mpr ht.2⟩
  simpa only [div_mul_cancel₀ _ htime.1.ne'] using hreg _ hu

/-- The two-sided analytic energy return is determined by this very same
flight, rather than by an unspecified return representative. -/
theorem ActualTurnAt.return_eq {V : ℝ → E → E} {launch : ℝ → E} {S : Set E}
    {φ : (ℝ × ℝ) × ℝ → E} {q : ℝ × ℝ} {T : ℝ} (h : ActualTurnAt V launch S φ q T)
    (hv : ContDiff ℝ 1 (V q.1)) (energy : E → ℝ) :
    actualEnergyReturn V launch S energy q = energy (φ (q,T)) :=
  h.isFirstReturn.actualEnergyReturn_eq hv

/-- The integral with the moving time written on a fixed interval. -/
def turnIntegral (rate : ℝ → E → ℝ) (φ : (ℝ × ℝ) × ℝ → E)
    (τ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ u in 0..1, τ q * rate q.1 (φ (q,u*τ q))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem turnIntegral_eq_timeIntegral (rate : ℝ → E → ℝ) (φ : (ℝ × ℝ) × ℝ → E)
    (τ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    turnIntegral rate φ τ q = ∫ t in 0..τ q, rate q.1 (φ (q,t)) := by
  rw [turnIntegral,intervalIntegral.integral_const_mul]
  simpa only [smul_eq_mul,zero_mul,one_mul] using
    intervalIntegral.smul_integral_comp_mul_right (a:=0) (b:=1)
      (f:=fun t => rate q.1 (φ (q,t))) (τ q)

/-- Compact uniform continuity is obtained on the scaled, actual paths.
This is the analytic-flight version of Waterdrop's normalized return integral. -/
theorem continuousAt_turnIntegral {rate : ℝ → E → ℝ} {φ : (ℝ × ℝ) × ℝ → E}
    {τ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hrate : Continuous (fun x : ℝ × E => rate x.1 x.2))
    (hτ : ContinuousAt τ p) (hT : 0 < τ p)
    (hφ : ∀ t ∈ Icc 0 (τ p), AnalyticAt ℝ φ (p,t))
    (hreg : ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc 0 (τ q), AnalyticAt ℝ φ (q,t))
    (hpos : ∀ᶠ q in 𝓝 p, 0 < τ q) :
    ContinuousAt (turnIntegral rate φ τ) p := by
  let F := fun z : (ℝ × ℝ) × ℝ => τ z.1 * rate z.1.1 (φ (z.1,z.2*τ z.1))
  have hF (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : ContinuousAt F (p,u) := by
    have hc := hτ.comp (f:=Prod.fst) (x:=(p,u)) continuousAt_fst
    have ht : u*τ p ∈ Icc 0 (τ p) := ⟨mul_nonneg hu.1 hT.le,mul_le_of_le_one_left hT.le hu.2⟩
    have hcφ : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => φ (z.1,z.2*τ z.1)) (p,u) :=
      (hφ _ ht).continuousAt.comp (f:=fun z : (ℝ × ℝ) × ℝ => (z.1,z.2*τ z.1))
        (x:=(p,u)) (continuousAt_fst.prodMk (continuousAt_snd.mul hc))
    exact hc.mul (hrate.continuousAt.comp ((continuousAt_fst.comp continuousAt_fst).prodMk hcφ))
  have hc : ∀ᶠ q in 𝓝 p, ContinuousOn (fun u => F (q,u)) (Icc (0:ℝ) 1) := by
    filter_upwards [hreg,hpos] with q hq hp
    intro u hu
    have ht : u*τ q ∈ Icc 0 (τ q) := ⟨mul_nonneg hu.1 hp.le,mul_le_of_le_one_left hp.le hu.2⟩
    have hcφ : ContinuousAt (fun u => φ (q,u*τ q)) u :=
      (hq _ ht).continuousAt.comp (f:=fun u : ℝ => (q,u*τ q)) (x:=u)
        (continuousAt_const.prodMk (continuousAt_id.mul continuousAt_const))
    exact (continuousAt_const.mul (hrate.continuousAt.comp
      (continuousAt_const.prodMk hcφ))).continuousWithinAt
  have H := Lower.uniform_slice isCompact_Icc hF
  rw [← uIcc_of_le (zero_le_one : (0:ℝ)≤1)] at H hc
  change Tendsto (fun q => ∫ u in 0..1, F (q,u)) (𝓝 p) (𝓝 (∫ u in 0..1, F (p,u)))
  exact H.tendsto_intervalIntegral_of_continuousOn hc

end SingleResidueQuartic
