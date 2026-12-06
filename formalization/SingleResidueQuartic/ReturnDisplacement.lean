module

public import SingleResidueQuartic.CompactZeroCount
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.IntervalIntegral

/-! Division by the perturbation parameter at an analytic return germ, and
the closed-interval fixed-point bound before and after the right limsup. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Filter Set MeasureTheory
open scoped Topology Interval

/-- The divided difference in the first variable, filled in by its derivative
at zero. Centering by `Δ (0,h)` makes this construction work for any analytic `Δ`. -/
def dividedDisplacement (Δ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 = 0 then deriv (fun e => Δ (e, p.2)) 0 else (Δ p - Δ (0, p.2)) / p.1

theorem mul_dividedDisplacement (Δ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    p.1 * dividedDisplacement Δ p = Δ p - Δ (0, p.2) := by
  obtain ⟨e, h⟩ := p
  by_cases he : e = 0
  · simp [dividedDisplacement, he]
  · simp [dividedDisplacement, he, mul_div_cancel₀]

private def parameterDeriv (Δ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ Δ p (1, 0)

private theorem analyticAt_parameterDeriv {Δ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΔ : AnalyticAt ℝ Δ p) : AnalyticAt ℝ (parameterDeriv Δ) p :=
  ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).analyticAt _).comp hΔ.fderiv

private def scaleParameter (t : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (t • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)

private theorem scaleParameter_apply (t : ℝ) (p : ℝ × ℝ) :
    scaleParameter t p = (t * p.1, p.2) := rfl

private theorem continuous_scaleParameter : Continuous scaleParameter := by
  have hc : Continuous (fun t : ℝ => t • ContinuousLinearMap.id ℝ ℝ) :=
    continuous_id.smul continuous_const
  exact (ContinuousLinearMap.prodMapL ℝ ℝ ℝ ℝ ℝ).continuous.comp (hc.prodMk continuous_const)

private theorem norm_scaleParameter_le_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖scaleParameter t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  simp only [scaleParameter_apply, Prod.norm_def, one_mul, norm_mul, max_le_iff]
  rw [Real.norm_of_nonneg ht.1]
  exact ⟨(mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (le_max_left _ _), le_max_right _ _⟩

/-- The ordinary divided difference extends **jointly analytically** at
`(0,h)`. The integral proof works over the real product, without choosing a
complexification for the return family. -/
theorem analyticAt_dividedDisplacement {Δ : ℝ × ℝ → ℝ} {h : ℝ}
    (hΔ : AnalyticAt ℝ Δ (0, h)) : AnalyticAt ℝ (dividedDisplacement Δ) (0, h) := by
  let G := fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, parameterDeriv Δ (t * p.1, p.2)
  have hG : AnalyticAt ℝ G (0, h) := by
    have hL : ∀ᵐ t, t ∈ Ι (0 : ℝ) 1 → ‖scaleParameter t‖ ≤ 1 :=
      .of_forall fun t ht => norm_scaleParameter_le_one
        (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ uIoc_subset_uIcc ht)
    have ha := (analyticAt_parameterDeriv hΔ).intervalIntegral_comp
      (a := 0) (b := 1) (L := scaleParameter) continuous_scaleParameter.aestronglyMeasurable hL
    have heq (p : ℝ × ℝ) (t : ℝ) : (0, h) + scaleParameter t (p - (0, h)) =
        (t * p.1, p.2) := by
      ext <;> simp [scaleParameter_apply]
    simpa only [G, heq] using ha
  apply hG.congr
  obtain ⟨r, hr, hrΔ⟩ := Metric.mem_nhds_iff.mp hΔ.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds (0, h) hr] with p hp
  have ha (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : AnalyticAt ℝ Δ (t * p.1, p.2) := by
    apply hrΔ
    have heq : (t * p.1, p.2) - (0, h) = scaleParameter t (p - (0, h)) := by
      simp [scaleParameter_apply]
    rw [Metric.mem_ball, dist_eq_norm, heq]
    exact ((scaleParameter t).le_of_opNorm_le (norm_scaleParameter_le_one ht) _).trans_lt
      (by simpa only [Metric.mem_ball, dist_eq_norm, one_mul] using hp)
  by_cases he : p.1 = 0
  · have hdp : AnalyticAt ℝ Δ (0, p.2) := by simpa using ha 0 (by simp)
    have hd := (hdp.differentiableAt.hasFDerivAt.comp (0 : ℝ)
      (hasFDerivAt_prodMk_left 0 p.2)).hasDerivAt.deriv
    simpa [G, dividedDisplacement, he, parameterDeriv, Function.comp_def] using hd.symm
  · have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun s => Δ (s * p.1, p.2)) (p.1 * parameterDeriv Δ (t * p.1, p.2)) t := by
      have ht' := ((hasDerivAt_id t).mul_const p.1).prodMk (hasDerivAt_const t p.2)
      have heq : (p.1, (0 : ℝ)) = p.1 • ((1 : ℝ), (0 : ℝ)) := by simp
      simpa only [Function.comp_def, id_eq, one_mul, heq, map_smul, smul_eq_mul, parameterDeriv] using
        (ha t ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t ht'
    have hc : ContinuousOn (fun t => p.1 * parameterDeriv Δ (t * p.1, p.2)) (Icc 0 1) := by
      intro t ht
      have hcont : ContinuousAt (fun s : ℝ => (s * p.1, p.2)) t := by fun_prop
      have hparam : ContinuousAt (parameterDeriv Δ) ((fun s : ℝ => (s * p.1, p.2)) t) :=
        (analyticAt_parameterDeriv (ha t ht)).continuousAt
      have hc' : ContinuousAt (fun s : ℝ => parameterDeriv Δ (s * p.1, p.2)) t :=
        ContinuousAt.comp (f := fun s : ℝ => (s * p.1, p.2)) (x := t) hparam hcont
      exact (continuousAt_const.mul hc').continuousWithinAt
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le zero_le_one] using hd) (hc.intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_const_mul, one_mul, zero_mul] at hFTC
    rw [dividedDisplacement, ite_eq_right he, eq_div_iff he, mul_comm]
    exact hFTC

/-- The paper's (unscaled) derivative of `ret_ε(h) - h` at `ε = 0`. -/
def firstVariation (ret : ℝ × ℝ → ℝ) (h : ℝ) : ℝ :=
  deriv (fun e => ret (e, h) - h) 0

/-- The filled-in analytic quotient of the energy displacement. -/
def normalizedReturnDisplacement (ret : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  dividedDisplacement (fun p => ret p - p.2)

@[simp]
theorem normalizedReturnDisplacement_zero (ret : ℝ × ℝ → ℝ) (h : ℝ) :
    normalizedReturnDisplacement ret (0, h) = firstVariation ret h := by
  simp [normalizedReturnDisplacement, dividedDisplacement, firstVariation]

theorem analyticAt_normalizedReturnDisplacement {ret : ℝ × ℝ → ℝ} {h : ℝ}
    (hret : AnalyticAt ℝ ret (0, h)) : AnalyticAt ℝ (normalizedReturnDisplacement ret) (0, h) :=
  analyticAt_dividedDisplacement (hret.fun_sub (analyticAt_snd (𝕜 := ℝ)))

theorem return_eq_energy_add_mul_normalizedDisplacement {ret : ℝ × ℝ → ℝ} {e h : ℝ}
    (hret0 : ret (0, h) = h) : ret (e, h) = h + e * normalizedReturnDisplacement ret (e, h) := by
  have heq := mul_dividedDisplacement (fun p => ret p - p.2) (e, h)
  have hd : e * normalizedReturnDisplacement ret (e, h) = ret (e, h) - h := by
    simpa only [normalizedReturnDisplacement, hret0, sub_self, sub_zero] using heq
  rw [hd, add_comm, sub_add_cancel]

theorem analyticAt_firstVariation {ret : ℝ × ℝ → ℝ} {h : ℝ}
    (hret : AnalyticAt ℝ ret (0, h)) : AnalyticAt ℝ (firstVariation ret) h := by
  have hd := analyticAt_normalizedReturnDisplacement hret
  simpa only [Function.comp_def, normalizedReturnDisplacement_zero] using
    hd.comp (analyticAt_const.prod analyticAt_id)

/-- Fixed points on the full compact set, not just in its interior. `ret` is
written in `(ε,h)` coordinates and has unperturbed slice equal to the identity.
For use with the paper, `ret` must be the actual first return in energy. -/
theorem eventually_fixedPoints_le_zeroOrderCount {ret : ℝ × ℝ → ℝ} {M : ℝ → ℝ}
    {K J : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J) (hJ : IsOpen J) (hJconn : IsPreconnected J)
    (hM : AnalyticOnNhd ℝ M J) (hMne : ∃ h ∈ J, M h ≠ 0)
    (hret : ∀ h ∈ K, AnalyticAt ℝ ret (0, h)) (hret0 : ∀ h ∈ K, ret (0, h) = h)
    (hbase : EqOn (firstVariation ret) M J) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, {h ∈ K | ret (e, h) = h}.encard ≤ (zeroOrderCount M K : ℕ∞) := by
  have hG (h : ℝ) (hh : h ∈ K) : AnalyticAt ℝ (normalizedReturnDisplacement ret) (0, h) :=
    analyticAt_normalizedReturnDisplacement (hret h hh)
  have hbase' : EqOn (fun h => normalizedReturnDisplacement ret (0, h)) M J := by
    intro h hh
    exact (normalizedReturnDisplacement_zero ret h).trans (hbase hh)
  have h := eventually_encard_zeros_le_zeroOrderCount hK hKJ hJ hJconn hM hMne hG hbase'
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, hpos] with e he hepos
  refine (encard_le_encard ?_).trans he
  rintro x ⟨hx, hfix⟩
  refine ⟨hx, (mul_eq_zero.mp ?_).resolve_left hepos.ne'⟩
  exact add_eq_left.mp ((return_eq_energy_add_mul_normalizedDisplacement
    (e := e) (hret0 x hx)).symm.trans hfix)

/-- Explicit per-family threshold and finiteness for the *closed* interval.
The natural cardinality is used only together with finiteness. -/
theorem exists_small_fixedPoint_count {ret : ℝ × ℝ → ℝ} {M : ℝ → ℝ}
    {a b : ℝ} {J : Set ℝ} (hI : Icc a b ⊆ J) (hJ : IsOpen J) (hJconn : IsPreconnected J)
    (hM : AnalyticOnNhd ℝ M J) (hMne : ∃ h ∈ J, M h ≠ 0)
    (hret : ∀ h ∈ Icc a b, AnalyticAt ℝ ret (0, h)) (hret0 : ∀ h ∈ Icc a b, ret (0, h) = h)
    (hbase : EqOn (firstVariation ret) M J) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e ∈ Ioo 0 δ,
      {h ∈ Icc a b | ret (e, h) = h}.Finite ∧
        {h ∈ Icc a b | ret (e, h) = h}.ncard ≤ zeroOrderCount M (Icc a b) := by
  have he := eventually_fixedPoints_le_zeroOrderCount isCompact_Icc hI hJ hJconn hM hMne hret hret0 hbase
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨δ, hδ, fun e he => encard_le_coe_iff_finite_ncard_le.mp (hsub ⟨hδU ?_, he.1⟩)⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he.1] using he.2

/-- The right-parameter limsup for one family. Extended cardinality rules out
accidentally treating a potentially infinite fixed set as empty. -/
def fixedPointLimsup (ret : ℝ × ℝ → ℝ) (K : Set ℝ) : ℕ∞ :=
  limsup (fun e : ℝ => {h ∈ K | ret (e, h) = h}.encard) (𝓝[>] 0)

theorem fixedPointLimsup_le_zeroOrderCount {ret : ℝ × ℝ → ℝ} {M : ℝ → ℝ}
    {K J : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J) (hJ : IsOpen J) (hJconn : IsPreconnected J)
    (hM : AnalyticOnNhd ℝ M J) (hMne : ∃ h ∈ J, M h ≠ 0)
    (hret : ∀ h ∈ K, AnalyticAt ℝ ret (0, h)) (hret0 : ∀ h ∈ K, ret (0, h) = h)
    (hbase : EqOn (firstVariation ret) M J) :
    fixedPointLimsup ret K ≤ (zeroOrderCount M K : ℕ∞) :=
  limsup_le_of_le isCobounded_le_of_bot
    (eventually_fixedPoints_le_zeroOrderCount hK hKJ hJ hJconn hM hMne hret hret0 hbase)

end SingleResidueQuartic
