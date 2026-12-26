module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.ODE.ExistUnique

/-! An analytic ODE flight tube gives a genuine analytic first return in energy.
The compact exclusion of early hits follows the owner's Waterdrop/PlanarDynamics
first-return construction. Here the terminal implicit function has analytic
regularity, and uniqueness compares solutions of the same actual ODE. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A returned energy witnessed by a solution of the specified vector field
from the specified section point, with no earlier positive hit. -/
def IsEnergyFirstReturn (V : ℝ → E → E) (launch : ℝ → E) (sectionSet : Set E)
    (energy : E → ℝ) (q : ℝ × ℝ) (r : ℝ) : Prop :=
  ∃ (T : ℝ) (path : ℝ → E), 0 < T ∧ path 0 = launch q.2 ∧ path 0 ∈ sectionSet ∧
    IsIntegralCurveOn path (fun _ => V q.1) (Icc 0 T) ∧ path T ∈ sectionSet ∧
    (∀ t ∈ Ioo 0 T, path t ∉ sectionSet) ∧ energy (path T) = r

/-- Different local solution representatives give the same actual return. -/
theorem IsEnergyFirstReturn.unique {V : ℝ → E → E} {launch : ℝ → E} {S : Set E}
    {energy : E → ℝ} {q : ℝ × ℝ} {r r' : ℝ} (hV : ContDiff ℝ 1 (V q.1))
    (hr : IsEnergyFirstReturn V launch S energy q r)
    (hr' : IsEnergyFirstReturn V launch S energy q r') : r = r' := by
  obtain ⟨T, f, hT, hf0, _, hf, hfT, hfavoid, rfl⟩ := hr
  obtain ⟨T', g, hT', hg0, _, hg, hgT, hgavoid, rfl⟩ := hr'
  let L := Icc (0 : ℝ) (min T T')
  have hfsub : L ⊆ Icc 0 T := Icc_subset_Icc_right (min_le_left _ _)
  have hgsub : L ⊆ Icc 0 T' := Icc_subset_Icc_right (min_le_right _ _)
  have hagree : EqOn f g L := by
    apply isPreconnected_Icc.ode_eqOn_of_contDiffAt (V := fun p => V q.1 p.2)
      (t0 := 0) (fun _ _ => (hV.comp contDiff_snd).contDiffAt)
      ⟨le_rfl, le_min hT.le hT'.le⟩ (hf0.trans hg0.symm)
    · exact fun t ht => (hf t (hfsub ht)).mono hfsub
    · exact fun t ht => (hg t (hgsub ht)).mono hgsub
  have ht : T = T' := by
    rcases lt_trichotomy T T' with hlt | heq | hgt
    · exact (hgavoid T ⟨hT, hlt⟩ ((hagree ⟨hT.le, le_min le_rfl hlt.le⟩) ▸ hfT)).elim
    · exact heq
    · exact (hfavoid T' ⟨hT', hgt⟩ ((hagree ⟨hT'.le, le_min hgt.le le_rfl⟩).symm ▸ hgT)).elim
  subst T'
  exact congrArg energy (hagree ⟨hT.le, le_min le_rfl le_rfl⟩)

/-- A single return function, independent of any particular local flight tube.
Its fallback off the actual return domain will not be counted on small parameters. -/
def actualEnergyReturn (V : ℝ → E → E) (launch : ℝ → E) (S : Set E)
    (energy : E → ℝ) (q : ℝ × ℝ) : ℝ :=
  open Classical in
  if h : ∃ r, IsEnergyFirstReturn V launch S energy q r then h.choose else 0

theorem IsEnergyFirstReturn.actualEnergyReturn_eq {V : ℝ → E → E} {launch : ℝ → E} {S : Set E}
    {energy : E → ℝ} {q : ℝ × ℝ} {r : ℝ} (hV : ContDiff ℝ 1 (V q.1))
    (hr : IsEnergyFirstReturn V launch S energy q r) : actualEnergyReturn V launch S energy q = r := by
  have hex : ∃ r, IsEnergyFirstReturn V launch S energy q r := ⟨r, hr⟩
  simpa only [actualEnergyReturn, dite_eq_left hex] using hex.choose_spec.unique hV hr

/-- Required ODE input to the analytic first-return theorem. The excess time
keeps the reference endpoint interior to a forward interval on which nearby
launches solve the *same* perturbed field. -/
structure AnalyticFlightTube (V : ℝ → E → E) (launch : ℝ → E) (p : ℝ × ℝ) (T : ℝ) where
  flow : (ℝ × ℝ) × ℝ → E
  regular : ∀ t ∈ Icc 0 T, AnalyticAt ℝ flow (p, t)
  extension : ℝ
  extension_pos : 0 < extension
  solves : ∀ᶠ q in 𝓝 p, flow (q, 0) = launch q.2 ∧
    IsIntegralCurveOn (fun t => flow (q, t)) (fun _ => V q.1) (Icc 0 (T + extension))

/-- Analytic form of the owner's scalar transverse time selection. -/
theorem exists_analyticAt_time_of_transverse {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {g : P × ℝ → ℝ} {p : P} {T : ℝ} (hg : AnalyticAt ℝ g (p, T)) (hzero : g (p, T) = 0)
    (htrans : deriv (fun t => g (p, t)) T ≠ 0) :
    ∃ τ : P → ℝ, τ p = T ∧ AnalyticAt ℝ τ p ∧
      (∀ᶠ q in 𝓝 p, g (q, τ q) = 0) ∧
      (∀ᶠ z : P × ℝ in 𝓝 (p, T), g z = 0 ↔ τ z.1 = z.2) := by
  let c := deriv (fun t => g (p, t)) T
  have hc : fderiv ℝ g (p, T) (0, 1) = c :=
    ((hg.differentiableAt.hasFDerivAt.comp T (hasFDerivAt_prodMk_right p T)).hasDerivAt.deriv).symm
  have hinv : (fderiv ℝ g (p, T) ∘L ContinuousLinearMap.inr ℝ P ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c htrans), ?_⟩
    apply ContinuousLinearMap.ext
    intro u
    change u * c = fderiv ℝ g (p, T) (0, u)
    have hu : ((0 : P), u) = u • ((0 : P), (1 : ℝ)) := by simp
    rw [hu, map_smul, hc]
    rfl
  have hC : ContDiffAt ℝ ω g (p, T) := hg.contDiffAt
  exact ⟨hC.implicitFunction (by simp) hinv, hC.implicitFunction_apply_self (by simp) hinv,
    (hC.contDiffAt_implicitFunction (by simp) hinv).analyticAt,
    by simpa only [hzero] using hC.eventually_apply_implicitFunction (by simp) hinv,
    by simpa only [hzero] using hC.eventually_apply_eq_iff_implicitFunction (by simp) hinv⟩

omit [NormedSpace ℝ E] in
/-- Compact exclusion of intermediate hits, with the two ends handled by
local uniqueness of the transverse section crossings. -/
private theorem eventually_avoids_before_hit {P : Type*} [TopologicalSpace P]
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

omit [NormedSpace ℝ E] in
/-- A point on the reference energy level other than its section point cannot
be in the closure of the energy-parametrized section. This allows open sections
without adding a global closedness hypothesis. -/
theorem not_mem_closure_energySection {launch : ℝ → E} {energy : E → ℝ} {J : Set ℝ}
    {x : E} (hlaunch : ContinuousAt launch (energy x)) (henergy : ContinuousAt energy x)
    (hparam : ∀ h ∈ J, energy (launch h) = h) (hx : launch (energy x) ≠ x) :
    x ∉ closure (launch '' J) := by
  have hc : ContinuousAt (fun y => (launch (energy y), y)) x :=
    (hlaunch.comp henergy).prodMk continuousAt_id
  have hopen : IsOpen {p : E × E | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hnear : ∀ᶠ y in 𝓝 x, launch (energy y) ≠ y := hc.eventually (hopen.mem_nhds hx)
  intro hcl
  obtain ⟨y, hy, hny⟩ := mem_closure_iff_nhds.mp hcl _ hnear
  obtain ⟨h, hh, rfl⟩ := hny
  exact hy (by rw [hparam h hh])

/-- Starting with an analytic ODE flight tube and an analytic transverse
section chart at the closed reference orbit, construct the actual energy
return germ. This proves existence nearby, agreement of all local branches
through ODE uniqueness and least positive time, and the reference value. -/
theorem analyticAt_actualEnergyReturn_of_transverseFlight {V : ℝ → E → E} {launch : ℝ → E}
    {S : Set E} {energy height : E → ℝ} {p : ℝ × ℝ} {T : ℝ}
    (A : AnalyticFlightTube V launch p T) (hT : 0 < T) (hV : ∀ e, ContDiff ℝ 1 (V e))
    (hstart : ∀ᶠ h in 𝓝 p.2, launch h ∈ S) (hclose : A.flow (p, T) = launch p.2)
    (hchart : ∀ᶠ x in 𝓝 (launch p.2), x ∈ S ↔ height x = 0)
    (hheight : AnalyticAt ℝ height (launch p.2)) (henergy : AnalyticAt ℝ energy (launch p.2))
    (hdepart : deriv (fun t => height (A.flow (p, t))) 0 ≠ 0)
    (harrive : deriv (fun t => height (A.flow (p, t))) T ≠ 0)
    (href : ∀ t ∈ Ioo 0 T, A.flow (p, t) ∉ closure S) :
    AnalyticAt ℝ (actualEnergyReturn V launch S energy) p ∧
      (∀ᶠ q in 𝓝 p, IsEnergyFirstReturn V launch S energy q
        (actualEnergyReturn V launch S energy q)) ∧
      actualEnergyReturn V launch S energy p = energy (launch p.2) := by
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
  have hfirst := eventually_avoids_before_hit hT hτ.continuousAt hτT
    (fun t ht => (A.regular t (Ioo_subset_Icc_self ht)).continuousAt) href hleave hterminal
  let R := fun q : ℝ × ℝ => energy (φ (q, τ q))
  have haR : AnalyticAt ℝ R p := by
    have ha : AnalyticAt ℝ (fun q : ℝ × ℝ => (q, τ q)) p := analyticAt_id.prod hτ
    exact (henergy.fun_comp_of_eq haT hclose').fun_comp_of_eq ha (by simp [hτT])
  have hactual : ∀ᶠ q in 𝓝 p, IsEnergyFirstReturn V launch S energy q (R q) := by
    filter_upwards [A.solves, hS, hτhit, hτrange, hfirst] with q hode hq hhit htime havoid
    have hsub : Icc 0 (τ q) ⊆ Icc 0 (T + A.extension) := Icc_subset_Icc_right htime.2.le
    exact ⟨τ q, fun t => φ (q, t), htime.1, hode.1, hq,
      fun t ht => (hode.2 t (hsub ht)).mono hsub, hhit, havoid, rfl⟩
  have heq : R =ᶠ[𝓝 p] actualEnergyReturn V launch S energy :=
    hactual.mono fun q hq => (hq.actualEnergyReturn_eq (hV q.1)).symm
  refine ⟨haR.congr heq, hactual.mp (heq.mono fun q hq hr => hq ▸ hr), ?_⟩
  rw [← heq.self_of_nhds, show R p = energy (φ (p, τ p)) from rfl, hτT, hclose']

/-- Local data at one reference energy of a period annulus. The height
function is only a local chart; it can be different at different energies. -/
structure TransverseEnergyFlight (V : ℝ → E → E) (launch : ℝ → E) (S : Set E)
    (energy : E → ℝ) (h : ℝ) where
  period : ℝ
  tube : AnalyticFlightTube V launch (0, h) period
  height : E → ℝ
  period_pos : 0 < period
  starts : ∀ᶠ h' in 𝓝 h, launch h' ∈ S
  closed : tube.flow ((0, h), period) = launch h
  chart : ∀ᶠ x in 𝓝 (launch h), x ∈ S ↔ height x = 0
  height_analytic : AnalyticAt ℝ height (launch h)
  energy_analytic : AnalyticAt ℝ energy (launch h)
  launch_energy : energy (launch h) = h
  depart : deriv (fun t => height (tube.flow ((0, h), t))) 0 ≠ 0
  arrive : deriv (fun t => height (tube.flow ((0, h), t))) period ≠ 0
  avoids_closure : ∀ t ∈ Ioo 0 period, tube.flow ((0, h), t) ∉ closure S

theorem TransverseEnergyFlight.actualReturn_germ {V : ℝ → E → E} {launch : ℝ → E}
    {S : Set E} {energy : E → ℝ} {h : ℝ} (A : TransverseEnergyFlight V launch S energy h)
    (hV : ∀ e, ContDiff ℝ 1 (V e)) :
    AnalyticAt ℝ (actualEnergyReturn V launch S energy) (0, h) ∧
      (∀ᶠ p in 𝓝 (0, h), IsEnergyFirstReturn V launch S energy p
        (actualEnergyReturn V launch S energy p)) ∧ actualEnergyReturn V launch S energy (0, h) = h := by
  simpa only [A.launch_energy] using analyticAt_actualEnergyReturn_of_transverseFlight
    A.tube A.period_pos hV A.starts A.closed A.chart A.height_analytic A.energy_analytic A.depart
    A.arrive A.avoids_closure

end SingleResidueQuartic
