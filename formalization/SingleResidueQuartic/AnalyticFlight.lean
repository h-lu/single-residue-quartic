module

public import SingleResidueQuartic.ActualReturn
public import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.ODE.ExistUnique

/-! Analytic dependence along a finite ODE flight. The path equation is
put on `[0,1]` by scaling time, and the path derivative of the Picard residual
is inverted as a Volterra operator. No smallness of the reference time or of
the field along the reference path is required. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Filter Set ContinuousMap MeasureTheory
open scoped Topology ContDiff Interval Nat

/-- Continuous paths over the closed unit interval. -/
abbrev UnitPath (E : Type*) [TopologicalSpace E] := C(Icc (0 : ℝ) 1, E)

section Volterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem isInvertible_one_sub_of_factorial_bound (K : E →L[ℝ] E) {M : ℝ}
    (hK : ∀ n : ℕ, ‖K ^ n‖ ≤ M ^ n / n !) : (1 - K).IsInvertible := by
  have hs : Summable (fun n : ℕ => K ^ n) :=
    Summable.of_norm_bounded (E := E →L[ℝ] E) (f := fun n : ℕ => K ^ n)
      (g := fun n : ℕ => M ^ n / n !) (Real.summable_pow_div_factorial M) hK
  let u : (E →L[ℝ] E)ˣ :=
    ⟨1 - K, ∑' n : ℕ, K ^ n, hs.one_sub_mul_tsum_pow, hs.tsum_pow_mul_one_sub⟩
  exact ⟨ContinuousLinearEquiv.ofUnit u, rfl⟩

set_option maxHeartbeats 1200000 in
/-- A pointwise-bounded state derivative followed by integration is a
Volterra operator. Its `n`-th power has the factorial bound, so the unit
minus this operator is invertible even when its norm exceeds one. -/
theorem isInvertible_one_sub_volterra (B : UnitPath E →L[ℝ] UnitPath E) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ (v : UnitPath E) t, ‖B v t‖ ≤ M * ‖v t‖) :
    ((1 : UnitPath E →L[ℝ] UnitPath E) - unitIntervalIntegral ∘L B).IsInvertible := by
  let K : UnitPath E →L[ℝ] UnitPath E := unitIntervalIntegral ∘L B
  have hp (n : ℕ) (v : UnitPath E) (t : Icc (0 : ℝ) 1) :
      ‖(K ^ n) v t‖ ≤ (M ^ n / n !) * (t : ℝ) ^ n * ‖v‖ := by
    induction n generalizing t with
    | zero => simpa using norm_coe_le_norm v t
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change ‖unitIntervalIntegral (B ((K ^ n) v)) t‖ ≤ _
      rw [unitIntervalIntegral_apply]
      let C := M * (M ^ n / n !) * ‖v‖
      have hC : 0 ≤ C := by positivity
      have hbound : ∀ s ∈ Ioc (0 : ℝ) t,
          ‖B ((K ^ n) v) (projIcc 0 1 zero_le_one s)‖ ≤ C * s ^ n := by
        intro s hs
        let u : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one s
        have hu : (u : ℝ) = s := by
          rw [show u = projIcc 0 1 zero_le_one s from rfl,
            projIcc_of_mem zero_le_one ⟨hs.1.le, hs.2.trans t.2.2⟩]
        calc
          _ ≤ M * ‖(K ^ n) v u‖ := hB _ _
          _ ≤ M * ((M ^ n / n !) * (u : ℝ) ^ n * ‖v‖) := mul_le_mul_of_nonneg_left (ih u) hM
          _ = C * s ^ n := by rw [hu]; unfold C; ring
      calc
        _ ≤ ∫ s in (0 : ℝ)..t, C * s ^ n :=
          intervalIntegral.norm_integral_le_of_norm_le t.2.1 (.of_forall hbound)
            ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _)
        _ = _ := by
          rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
            sub_zero, pow_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
          unfold C
          have hn : (n ! : ℝ) ≠ 0 := by positivity
          have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn, hn']
          ring
  have hKn (n : ℕ) : ‖K ^ n‖ ≤ M ^ n / n ! := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro t
    exact (hp n v t).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ t.2.1 t.2.2)) (norm_nonneg _))
  exact isInvertible_one_sub_of_factorial_bound K hKn

end Volterra

section Picard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant extension of a unit path, used only on the unit interval in
solution statements. -/
def UnitPath.extend (path : UnitPath E) (t : ℝ) : E :=
  path (projIcc 0 1 zero_le_one t)

omit [NormedSpace ℝ E] in
theorem UnitPath.extend_of_mem (path : UnitPath E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    path.extend t = path ⟨t, ht⟩ := by
  rw [UnitPath.extend, projIcc_of_mem zero_le_one ht]

omit [NormedSpace ℝ E] in
theorem UnitPath.continuous_extend (path : UnitPath E) : Continuous path.extend :=
  path.continuous.comp continuous_projIcc

variable [CompleteSpace E]

private theorem unitPath_picard_iff {V : E → E} {x : E} {w B : UnitPath E}
    (hB : ∀ t, B t = V (w t)) :
    (w = ContinuousMap.const _ x + unitIntervalIntegral B) ↔
      w.extend 0 = x ∧ IsIntegralCurveOn w.extend (fun _ => V) (Icc 0 1) := by
  have heq (t : ℝ) : B.extend t = V (w.extend t) := hB _
  constructor
  · intro hw
    have hInt : EqOn w.extend (fun t => x + ∫ s in (0 : ℝ)..t, B.extend s) (Icc 0 1) := by
      intro t ht
      rw [w.extend_of_mem ht]
      exact congrArg (fun p : UnitPath E => p ⟨t, ht⟩) hw |>.trans (by simp [UnitPath.extend])
    refine ⟨by simpa using hInt (x := 0) (by simp), fun t ht => ?_⟩
    have hd := (B.continuous_extend.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add x
    change HasDerivWithinAt w.extend (V (w.extend t)) (Icc 0 1) t
    rw [← heq t]
    exact hd.hasDerivWithinAt.congr_of_mem hInt ht
  · rintro ⟨h0, hcurve⟩
    apply ContinuousMap.ext
    intro t
    have ht := t.property
    have hsub : Icc (0 : ℝ) (t : ℝ) ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
    have hd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) : HasDerivAt w.extend (B.extend s) s := by
      rw [heq]
      exact (hcurve s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      w.continuous_extend.continuousOn hd (B.continuous_extend.intervalIntegrable 0 t)
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, unitIntervalIntegral_apply]
    change w t = x + ∫ s in (0 : ℝ)..t, B.extend s
    rw [hFTC, h0, add_comm, sub_add_cancel, w.extend_of_mem ht]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

set_option maxHeartbeats 650000 in
/-- Analytic dependence on parameters for a unit-time ODE, once the field
applied pointwise to a path is jointly analytic on the Banach space of paths.
The reference can be an arbitrarily long flight rescaled to the unit interval. -/
theorem exists_analytic_unitFlight {V : P → E → E} {launch : P → E} {a : P} {w₀ : UnitPath E}
    (G : P × UnitPath E → UnitPath E) (hG : ∀ p t, G p t = V p.1 (p.2 t))
    (hGa : AnalyticAt ℝ G (a, w₀)) (hV : ContDiff ℝ 1 (V a)) (hlaunch : AnalyticAt ℝ launch a)
    (hstart : w₀.extend 0 = launch a)
    (hcurve : IsIntegralCurveOn w₀.extend (fun _ => V a) (Icc 0 1)) :
    ∃ w : P → UnitPath E, AnalyticAt ℝ w a ∧ w a = w₀ ∧
      ∀ᶠ p in 𝓝 a, (w p).extend 0 = launch p ∧
        IsIntegralCurveOn (w p).extend (fun _ => V p) (Icc 0 1) := by
  let R : P × UnitPath E → UnitPath E :=
    fun p => p.2 - ContinuousMap.const _ (launch p.1) - unitIntervalIntegral (G p)
  have hR : AnalyticAt ℝ R (a, w₀) := by
    let C : E →L[ℝ] UnitPath E := ContinuousLinearMap.const ℝ _
    have hl : AnalyticAt ℝ (fun p : P × UnitPath E => launch p.1) (a, w₀) :=
      hlaunch.fun_comp_of_eq analyticAt_fst rfl
    have h₁ : AnalyticAt ℝ (fun p : P × UnitPath E => ContinuousMap.const _ (launch p.1)) (a, w₀) :=
      (C.analyticAt _).fun_comp_of_eq hl rfl
    have h₂ : AnalyticAt ℝ (fun p => unitIntervalIntegral (G p)) (a, w₀) :=
      ((unitIntervalIntegral (E := E)).analyticAt _).fun_comp_of_eq hGa rfl
    exact (analyticAt_snd.fun_sub h₁).fun_sub h₂
  have hRiff (p : P) (w : UnitPath E) : R (p, w) = 0 ↔
      w.extend 0 = launch p ∧ IsIntegralCurveOn w.extend (fun _ => V p) (Icc 0 1) := by
    rw [show R (p, w) = w - (ContinuousMap.const _ (launch p) + unitIntervalIntegral (G (p, w)))
      by simp [R, sub_add_eq_sub_sub], sub_eq_zero]
    exact unitPath_picard_iff (hG (p, w))
  have hR0 : R (a, w₀) = 0 := (hRiff a w₀).mpr ⟨hstart, hcurve⟩
  have hGa' : AnalyticAt ℝ (fun w => G (a, w)) w₀ :=
    hGa.fun_comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  let B := fderiv ℝ (fun w => G (a, w)) w₀
  have hB (v : UnitPath E) (t : Icc (0 : ℝ) 1) : B v t = fderiv ℝ (V a) (w₀ t) (v t) := by
    let ev : UnitPath E →L[ℝ] E := ContinuousMap.evalCLM ℝ t
    have hd := ev.hasFDerivAt.comp w₀ hGa'.differentiableAt.hasFDerivAt
    have hd' := ((hV.differentiable (by simp) (w₀ t)).hasFDerivAt).comp w₀ ev.hasFDerivAt
    have heq : (ev ∘ fun w => G (a, w)) =ᶠ[𝓝 w₀] (V a ∘ ev) :=
      Eventually.of_forall (fun w => hG (a, w) t)
    exact congrArg (fun L : UnitPath E →L[ℝ] E => L v) ((hd.congr_of_eventuallyEq heq.symm).unique hd')
  have hcont : Continuous (fun t : Icc (0 : ℝ) 1 => ‖fderiv ℝ (V a) (w₀ t)‖) :=
    ((hV.continuous_fderiv (by simp)).comp w₀.continuous).norm
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hB' (v : UnitPath E) (t : Icc (0 : ℝ) 1) : ‖B v t‖ ≤ max M 0 * ‖v t‖ := by
    rw [hB]
    apply ContinuousLinearMap.le_of_opNorm_le
    exact (by simpa only [norm_norm] using hM t (mem_univ t) : ‖fderiv ℝ (V a) (w₀ t)‖ ≤ M).trans
      (le_max_left _ _)
  have hRpart : HasFDerivAt (fun w => R (a, w)) (1 - unitIntervalIntegral ∘L B) w₀ := by
    have hd := (unitIntervalIntegral (E := E)).hasFDerivAt.comp w₀ hGa'.differentiableAt.hasFDerivAt
    exact ((hasFDerivAt_id w₀).sub_const (ContinuousMap.const _ (launch a))).sub
      (show HasFDerivAt (fun w => unitIntervalIntegral (G (a, w))) (unitIntervalIntegral ∘L B) w₀ from hd)
  have heq := (hR.differentiableAt.hasFDerivAt.comp w₀ (hasFDerivAt_prodMk_right a w₀)).unique hRpart
  have hinv : (fderiv ℝ R (a, w₀) ∘L ContinuousLinearMap.inr ℝ P (UnitPath E)).IsInvertible := by
    rw [heq]
    exact isInvertible_one_sub_volterra B (le_max_right _ _) hB'
  have hC : ContDiffAt ℝ ω R (a, w₀) := hR.contDiffAt
  let w := hC.implicitFunction (by simp) hinv
  have hevent : ∀ᶠ p in 𝓝 a, R (p, w p) = 0 := by
    simpa only [w, hR0] using hC.eventually_apply_implicitFunction (by simp) hinv
  exact ⟨w, (hC.contDiffAt_implicitFunction (by simp) hinv).analyticAt,
    hC.implicitFunction_apply_self (by simp) hinv, hevent.mono fun p hp => (hRiff _ _).mp hp⟩

end Picard

section FiniteFlight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A fixed-time sample of the local ODE flow. The existential asks for a
solution of the time-rescaled equation on the entire closed unit interval. -/
def finiteFlightSample (V : ℝ → E → E) (launch : ℝ → E) (p : (ℝ × ℝ) × ℝ) : E :=
  open Classical in
  if h : ∃ γ : ℝ → E, γ 0 = launch p.1.2 ∧
    IsIntegralCurveOn γ (fun _ x => p.2 • V p.1.1 x) (Icc 0 1)
  then h.choose 1 else launch p.1.2

omit [CompleteSpace E] in
theorem finiteFlightSample_eq_of_solution {V : ℝ → E → E} {launch : ℝ → E}
    {p : (ℝ × ℝ) × ℝ} {γ : ℝ → E} (hV : ContDiff ℝ 1 (V p.1.1))
    (hstart : γ 0 = launch p.1.2)
    (hsol : IsIntegralCurveOn γ (fun _ x => p.2 • V p.1.1 x) (Icc 0 1)) :
    finiteFlightSample V launch p = γ 1 := by
  have he : ∃ γ : ℝ → E, γ 0 = launch p.1.2 ∧
      IsIntegralCurveOn γ (fun _ x => p.2 • V p.1.1 x) (Icc 0 1) := ⟨γ, hstart, hsol⟩
  have hreg : ContDiff ℝ 1 (fun q : ℝ × E => p.2 • V p.1.1 q.2) :=
    contDiff_const.smul (hV.comp contDiff_snd)
  have hagree := isPreconnected_Icc.ode_eqOn_of_contDiffAt (V := fun q => p.2 • V p.1.1 q.2)
    (I := Icc 0 1) (fun _ _ => hreg.contDiffAt) (by simp : (0 : ℝ) ∈ Icc 0 1)
    (he.choose_spec.1.trans hstart.symm) he.choose_spec.2 hsol
  rw [finiteFlightSample, dite_eq_left he]
  exact hagree (by simp)

omit [CompleteSpace E] in
private theorem isIntegralCurveOn_scale {V : E → E} {γ : ℝ → E} {K L : Set ℝ} {T : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ => V) L) (hscale : MapsTo (fun t => t * T) K L) :
    IsIntegralCurveOn (fun t => γ (t * T)) (fun _ x => T • V x) K :=
  fun t ht => (hγ _ (hscale ht)).scomp t (hasDerivAt_mul_const T).hasDerivWithinAt hscale

private theorem mul_mem_Icc_of_mem_unit {t T : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hT : 0 ≤ T) :
    t * T ∈ Icc 0 T := ⟨mul_nonneg ht.1 hT, mul_le_of_le_one_left hT ht.2⟩

set_option maxHeartbeats 950000 in
/-- Assemble an analytic flight tube from a reference solution on a slightly
longer closed interval. Regularity in the duration follows by putting the
duration into the scaled field. The samples glue by ODE uniqueness, including
at `t = 0`, where the unit-interval reference is the constant path. -/
theorem exists_analyticFlightTube_of_pathLift {V : ℝ → E → E} {launch : ℝ → E} {h T B : ℝ}
    (hT : 0 ≤ T) (hTB : T < B) (hV : ∀ e, ContDiff ℝ 1 (V e)) (hlaunch : AnalyticAt ℝ launch h)
    (G : ℝ × UnitPath E → UnitPath E) (hG : ∀ p t, G p t = V p.1 (p.2 t))
    (hGa : ∀ w, AnalyticAt ℝ G (0, w))
    (γ : ℝ → E) (hγ0 : γ 0 = launch h) (hγ : IsIntegralCurveOn γ (fun _ => V 0) (Icc 0 B)) :
    ∃ A : AnalyticFlightTube V launch (0, h) T,
      EqOn (fun t => A.flow ((0, h), t)) γ (Icc 0 B) := by
  let P := (ℝ × ℝ) × ℝ
  let θ : ℝ → P := fun t => ((0, h), t)
  let scaledV (p : P) (x : E) := p.2 • V p.1.1 x
  let init (p : P) := launch p.1.2
  let liftArg (p : P × UnitPath E) : ℝ × UnitPath E := (p.1.1.1, p.2)
  let lift (p : P × UnitPath E) : UnitPath E := p.1.2 • G (liftArg p)
  have hLift (p : P × UnitPath E) (s : Icc (0 : ℝ) 1) : lift p s = scaledV p.1 (p.2 s) := by
    simp only [lift, scaledV, ContinuousMap.smul_apply, hG, liftArg]
  have hγcont : ContinuousOn γ (Icc 0 B) := fun t ht => (hγ t ht).continuousWithinAt
  have scaledRef {t : ℝ} (ht : t ∈ Icc 0 B) :
      IsIntegralCurveOn (fun s => γ (s * t)) (fun _ => scaledV (θ t)) (Icc 0 1) :=
    isIntegralCurveOn_scale hγ (fun _ hs => ⟨(mul_mem_Icc_of_mem_unit hs ht.1).1,
      (mul_mem_Icc_of_mem_unit hs ht.1).2.trans ht.2⟩)
  have hgerm (t : ℝ) (ht : t ∈ Icc 0 B) : ∃ w : P → UnitPath E,
      AnalyticAt ℝ w (θ t) ∧
      ∀ᶠ p in 𝓝 (θ t), (w p).extend 0 = init p ∧
        IsIntegralCurveOn (w p).extend (fun _ => scaledV p) (Icc 0 1) := by
    let w₀ : UnitPath E := ⟨fun s => γ (s * t), hγcont.comp_continuous (by fun_prop)
      (fun s => ⟨(mul_mem_Icc_of_mem_unit s.2 ht.1).1, (mul_mem_Icc_of_mem_unit s.2 ht.1).2.trans ht.2⟩)⟩
    have hw₀eq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : w₀.extend s = γ (s * t) := w₀.extend_of_mem hs
    have hwa (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt w₀.extend (scaledV (θ t) (w₀.extend s)) (Icc 0 1) s := by
      rw [hw₀eq s hs]
      exact (scaledRef ht s hs).congr_of_mem hw₀eq hs
    have hl₁ : AnalyticAt ℝ liftArg (θ t, w₀) :=
      ((analyticAt_fst.comp analyticAt_fst).comp analyticAt_fst).prod analyticAt_snd
    have hDur : AnalyticAt ℝ (fun p : P × UnitPath E => p.1.2) (θ t, w₀) :=
      analyticAt_snd.comp analyticAt_fst
    have hLiftA : AnalyticAt ℝ lift (θ t, w₀) :=
      hDur.fun_smul ((hGa w₀).fun_comp_of_eq hl₁ rfl)
    have hInit : AnalyticAt ℝ init (θ t) :=
      hlaunch.fun_comp_of_eq (analyticAt_snd.comp analyticAt_fst) rfl
    have hV0 : ContDiff ℝ 1 (scaledV (θ t)) := contDiff_const.smul (hV 0)
    have hstart : w₀.extend 0 = init (θ t) := by rw [hw₀eq 0 (by simp), zero_mul]; exact hγ0
    obtain ⟨w, hw, _, hsol⟩ := exists_analytic_unitFlight lift hLift hLiftA hV0 hInit hstart hwa
    exact ⟨w, hw, hsol⟩
  let sample := finiteFlightSample V launch
  have hsample (t : ℝ) (ht : t ∈ Icc 0 B) : AnalyticAt ℝ sample (θ t) := by
    obtain ⟨w, hw, hsol⟩ := hgerm t ht
    let ev : UnitPath E →L[ℝ] E := ContinuousMap.evalCLM ℝ ⟨1, by simp⟩
    apply ((ev.analyticAt _).comp hw).congr
    filter_upwards [hsol] with p hp
    exact ((finiteFlightSample_eq_of_solution (hV p.1.1) hp.1 hp.2).trans
      ((w p).extend_of_mem (t := 1) (by simp))).symm
  have hB : 0 < B := hT.trans_lt hTB
  obtain ⟨w, _, hsol⟩ := hgerm B ⟨hB.le, le_rfl⟩
  have hpB : Tendsto (fun q : ℝ × ℝ => (q, B)) (𝓝 (0, h)) (𝓝 (θ B)) :=
    continuousAt_id.prodMk continuousAt_const
  have hsolve : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, h), sample (q, 0) = launch q.2 ∧
      IsIntegralCurveOn (fun t => sample (q, t)) (fun _ => V q.1) (Icc 0 (T + (B - T))) := by
    filter_upwards [hpB hsol] with q hq
    let f := fun t : ℝ => (w (q, B)).extend (t * B⁻¹)
    have hf0 : f 0 = launch q.2 := by simpa only [f, zero_mul, init] using hq.1
    have hscaled : MapsTo (fun t => t * B⁻¹) (Icc 0 B) (Icc 0 1) := by
      intro t ht
      exact ⟨mul_nonneg ht.1 (inv_nonneg.mpr hB.le), (div_le_one hB).mpr ht.2⟩
    have hf (t : ℝ) (ht : t ∈ Icc 0 B) : HasDerivWithinAt f (V q.1 (f t)) (Icc 0 B) t := by
      have hd := (isIntegralCurveOn_scale hq.2 hscaled) t ht
      simpa only [scaledV, smul_smul, inv_mul_cancel₀ hB.ne', one_smul, f] using hd
    have hagree (t : ℝ) (ht : t ∈ Icc 0 B) : sample (q, t) = f t := by
      have hmaps : MapsTo (fun s => s * t) (Icc 0 1) (Icc 0 B) := fun _ hs =>
        ⟨(mul_mem_Icc_of_mem_unit hs ht.1).1, (mul_mem_Icc_of_mem_unit hs ht.1).2.trans ht.2⟩
      have heq := finiteFlightSample_eq_of_solution (p := (q, t)) (hV q.1)
        (show f (0 * t) = launch q.2 by rw [zero_mul, hf0]) (isIntegralCurveOn_scale hf hmaps)
      simpa only [one_mul] using heq
    rw [show T + (B - T) = B by ring]
    refine ⟨(hagree 0 ⟨le_rfl, hB.le⟩).trans hf0, fun t ht => ?_⟩
    change HasDerivWithinAt (fun s => sample (q, s)) (V q.1 (sample (q, t))) (Icc 0 B) t
    rw [hagree t ht]
    exact (hf t ht).congr_of_mem hagree ht
  refine ⟨⟨sample, fun t ht => hsample t ⟨ht.1, ht.2.trans hTB.le⟩, B - T, sub_pos.mpr hTB, hsolve⟩, ?_⟩
  intro t ht
  have heq := finiteFlightSample_eq_of_solution (p := θ t) (hV 0)
    (show γ (0 * t) = launch h by rw [zero_mul, hγ0]) (scaledRef ht)
  simpa only [one_mul] using heq

end FiniteFlight

end SingleResidueQuartic
