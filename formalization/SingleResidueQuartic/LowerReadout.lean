module

public import SingleResidueQuartic.LowerCrossings
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From phase levels to simple zeros of the limiting residue

The unique upper-half-plane root is analytic in the actual pencil parameter,
not just in the height coordinate. A single rational phase excludes the finite
critical set of its slope on the compact parameter interval.
-/

@[expose] public noncomputable section

open Set Filter Polynomial
open scoped Topology Polynomial

namespace SingleResidueQuartic.Lower

/-- The compact parameter interval, using the exact `t = -1/g(w)` readout. -/
def HeightBranch.parameters {n : ℕ} (B : HeightBranch n) : Set ℝ := B.parameter '' heightBand n

theorem HeightBranch.parameters_compact {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) :
    IsCompact B.parameters := isCompact_Icc.image_of_continuousOn (B.continuous_parameter hn)

theorem HeightBranch.parameters_connected {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) :
    IsConnected B.parameters :=
  (isConnected_Icc ((poleHeight_mem (j := 0) (n := n) (by omega)).2)).image _ (B.continuous_parameter hn)

theorem HeightBranch.parameter_mem_interior {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n)
    {y : ℝ} (hy : y ∈ Ioo (poleHeight n 0) 1) : B.parameter y ∈ interior B.parameters := by
  have hab : poleHeight n 0 ≤ 1 := hy.1.le.trans hy.2.le
  have hc := B.continuous_parameter hn
  have hi := B.parameter_injOn hn
  have h₀ : poleHeight n 0 ∈ heightBand n := ⟨le_rfl, hab⟩
  have h₁ : 1 ∈ heightBand n := ⟨hab, le_rfl⟩
  have hY : y ∈ heightBand n := Ioo_subset_Icc_self hy
  have hord := (B.parameters_connected hn).isPreconnected.ordConnected
  have ht₀ : B.parameter (poleHeight n 0) ∈ B.parameters := mem_image_of_mem _ h₀
  have ht₁ : B.parameter 1 ∈ B.parameters := mem_image_of_mem _ h₁
  rcases hc.strictMonoOn_of_injOn_Icc' hab hi with hm | hm
  · refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
      (Ioo_mem_nhds (hm h₀ hY hy.1) (hm hY h₁ hy.2)) ?_)
    exact Ioo_subset_Icc_self.trans (hord.out ht₀ ht₁)
  · refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
      (Ioo_mem_nhds (hm hY h₁ hy.2) (hm h₀ hY hy.1)) ?_)
    exact Ioo_subset_Icc_self.trans (hord.out ht₁ ht₀)

private theorem unique_upper_root {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ≠ 0)
    {a z : ℂ} (ha : 0 < a.im) (hz : 0 < z.im)
    (har : (pencil n (t : ℂ)).eval a = 0) (hzr : (pencil n (t : ℂ)).eval z = 0) : z = a := by
  let s := -t⁻¹
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hscale : levelPolynomial n (s : ℂ) = C (s : ℂ) * pencil n (t : ℂ) := by
    simp only [levelPolynomial, pencil, s, Complex.ofReal_neg, Complex.ofReal_inv,
      mul_sub, mul_neg, ← mul_assoc, ← C_mul, neg_mul, inv_mul_cancel₀ ht', map_neg, C_1,
      neg_mul, one_mul, sub_neg_eq_add]
    ring
  have har' : (levelPolynomial n (s : ℂ)).eval a = 0 := by rw [hscale, eval_mul, har, mul_zero]
  have hzr' : (levelPolynomial n (s : ℂ)).eval z = 0 := by rw [hscale, eval_mul, hzr, mul_zero]
  exact (level_root_saturation hn ha har').2.2 z hz hzr'

/-- The upper root in the actual `t` parameter. Only its values at parameters
with an upper root are used. -/
def markedPencilRoot (n : ℕ) (t : ℝ) : ℂ :=
  Classical.epsilon (fun a => 0 < a.im ∧ (pencil n (t : ℂ)).eval a = 0)

theorem markedPencilRoot_eq {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ≠ 0)
    {a : ℂ} (ha : 0 < a.im) (har : (pencil n (t : ℂ)).eval a = 0) : markedPencilRoot n t = a := by
  have h := Classical.epsilon_spec (p := fun w : ℂ => 0 < w.im ∧ (pencil n (t : ℂ)).eval w = 0)
    ⟨a, ha, har⟩
  exact unique_upper_root hn ht ha h.1 har h.2

theorem HeightBranch.markedPencilRoot_parameter {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n)
    {y : ℝ} (hy : y ∈ heightBand n) : markedPencilRoot n (B.parameter y) = B.point y := by
  obtain ⟨hs, hroot, _, _⟩ := B.pencil_root hn hy
  exact markedPencilRoot_eq hn (neg_ne_zero.mpr (inv_ne_zero hs))
    (by simpa using (poleHeight_pos n 0).trans_le hy.1) hroot

private theorem pencil_joint_analytic (n : ℕ) (t a : ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => (pencil n p.1).eval p.2) (t,a) := by
  have ap (P : ℂ[X]) : AnalyticAt ℂ (fun p : ℂ × ℂ => P.eval p.2) (t,a) := by
    have hP : AnalyticAt ℂ (fun z : ℂ => P.eval z) a :=
      AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P a (mem_univ a)
    have hs : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) (t,a) := analyticAt_snd
    exact hP.comp hs
  simpa only [pencil, eval_sub, eval_mul, eval_C, eval_neg] using
    (ap ((denominator n).map (Rat.castHom ℂ))).fun_neg.fun_sub
      (analyticAt_fst.fun_mul (ap ((numerator n).map (Rat.castHom ℂ))))

/-- Analyticity in the affine parameter past the endpoints of the compact image. -/
theorem HeightBranch.markedRoot_analytic {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) :
    AnalyticOnNhd ℝ (markedPencilRoot n) B.parameters := by
  rintro t ⟨y, hy, rfl⟩
  let t := B.parameter y
  let a := B.point y
  have ha : 0 < a.im := by simpa [a] using (poleHeight_pos n 0).trans_le hy.1
  obtain ⟨hs, hroot, hsimple, _⟩ := B.pencil_root hn hy
  have ht : t ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hs)
  have hnz : deriv (fun w : ℂ => (pencil n (t : ℂ)).eval w) a ≠ 0 := by
    rwa [Polynomial.deriv]
  obtain ⟨z, hz, hzval, hzeq, _⟩ := (pencil_joint_analytic n (t : ℂ) a).exists_analyticAt_eventually_eq_zero_iff
    hroot hnz
  change AnalyticAt ℂ z (t : ℂ) at hz
  change z (t : ℂ) = a at hzval
  change ∀ᶠ x in 𝓝 (t : ℂ), (pencil n x).eval (z x) = 0 at hzeq
  have htcast : AnalyticAt ℝ (fun x : ℝ => (x : ℂ)) t := Complex.ofRealCLM.analyticAt t
  have ha' : AnalyticAt ℝ (fun t' : ℝ => z (t' : ℂ)) t :=
    (hz.restrictScalars (𝕜 := ℝ)).comp htcast
  have him : 0 < (z (t : ℂ)).im := hzval.symm ▸ ha
  have hh₁ : ∀ᶠ t' : ℝ in 𝓝 t, 0 < (z (t' : ℂ)).im :=
    (Complex.continuous_im.continuousAt.comp ha'.continuousAt) (Ioi_mem_nhds him)
  have hh₂ : ∀ᶠ t' : ℝ in 𝓝 t, (pencil n (t' : ℂ)).eval (z (t' : ℂ)) = 0 :=
    Complex.continuous_ofReal.continuousAt hzeq
  have hh₃ : ∀ᶠ t' : ℝ in 𝓝 t, t' ≠ 0 := (isOpen_ne.mem_nhds ht)
  apply ha'.congr
  filter_upwards [hh₁, hh₂, hh₃] with t' him hz' ht'
  exact (markedPencilRoot_eq hn ht' him hz').symm

private theorem im_marked_pos {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) {t : ℝ}
    (ht : t ∈ B.parameters) : 0 < (markedPencilRoot n t).im := by
  obtain ⟨y, hy, rfl⟩ := ht
  rw [B.markedPencilRoot_parameter hn hy, B.point_im]
  exact (poleHeight_pos n 0).trans_le hy.1

/-- Angular slope, `Re(a(t))/Im(a(t))`. Its derivative and the derivative of
the argument vanish at exactly the same parameters in the upper half-plane. -/
def markedSlope (n : ℕ) (t : ℝ) : ℝ := (markedPencilRoot n t).re / (markedPencilRoot n t).im

theorem HeightBranch.markedSlope_analytic {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) :
    AnalyticOnNhd ℝ (markedSlope n) B.parameters := fun t ht =>
  ((Complex.reCLM.analyticAt _).comp (B.markedRoot_analytic hn t ht)).div
    ((Complex.imCLM.analyticAt _).comp (B.markedRoot_analytic hn t ht)) (im_marked_pos hn B ht).ne'

private theorem exists_noncritical_parameter {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) :
    ∃ t ∈ B.parameters, deriv (markedSlope n) t ≠ 0 := by
  let a := poleHeight n 0
  let b := poleHeight n 1
  have ha : a ∈ heightBand n := poleHeight_mem (by omega)
  have hb : b ∈ heightBand n := poleHeight_mem (by omega)
  let p := B.parameter a
  let q := B.parameter b
  have hp : p ∈ B.parameters := mem_image_of_mem _ ha
  have hq : q ∈ B.parameters := mem_image_of_mem _ hb
  have hdiff : markedSlope n p ≠ markedSlope n q := by
    intro he
    have hx := B.angular_excursion hn (j := 0) (by omega)
    have hv : (B.point b).arg = (B.point a).arg := by
      have hAp := im_marked_pos hn B hp
      have hAq := im_marked_pos hn B hq
      rw [show B.point b = markedPencilRoot n q from (B.markedPencilRoot_parameter hn hb).symm,
        show B.point a = markedPencilRoot n p from (B.markedPencilRoot_parameter hn ha).symm,
        Complex.arg_eq_pi_div_two_sub_arctan_of_im_pos hAp, Complex.arg_eq_pi_div_two_sub_arctan_of_im_pos hAq]
      rw [← markedSlope, ← markedSlope, he]
    change 1 / 64 < |(B.point b).arg - (B.point a).arg| at hx
    rw [hv, sub_self, abs_zero] at hx
    norm_num at hx
  have hder {p q : ℝ} (hp : p ∈ B.parameters) (hq : q ∈ B.parameters) (hle : p < q)
      (hd : markedSlope n p ≠ markedSlope n q) : ∃ t ∈ B.parameters, deriv (markedSlope n) t ≠ 0 := by
    have hsub := (B.parameters_connected hn).isPreconnected.ordConnected.out hp hq
    have han := (B.markedSlope_analytic hn).mono hsub
    obtain ⟨t, hti, h⟩ := exists_deriv_eq_slope _ hle han.continuousOn
      (fun t ht => (han t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    exact ⟨t, hsub (Ioo_subset_Icc_self hti), h ▸ div_ne_zero (sub_ne_zero.mpr hd.symm)
      (sub_ne_zero.mpr hle.ne')⟩
  have hpq : p ≠ q := fun he => hdiff (congrArg (markedSlope n) he)
  rcases lt_or_gt_of_ne hpq with hl | hl
  · exact hder hp hq hl hdiff
  · exact hder hq hp hl hdiff.symm

/-- The phase has only finitely many critical parameters on this compact interval. -/
theorem HeightBranch.finite_critical_parameters {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) :
    {t ∈ B.parameters | deriv (markedSlope n) t = 0}.Finite := by
  obtain ⟨t, ht, htz⟩ := exists_noncritical_parameter hn B
  exact (B.markedSlope_analytic hn).deriv.finite_setOf_mem_and_eq_zero_of_isCompact
    (B.parameters_connected hn).isPreconnected ht htz (B.parameters_compact hn) Subset.rfl

/-- A phase in `ℚ(i)` with real part 1. -/
def rationalPhase (q : ℚ) : ℂ := 1 + (q : ℂ) * Complex.I

@[simp] theorem rationalPhase_re (q : ℚ) : (rationalPhase q).re = 1 := by
  simp [rationalPhase, Complex.mul_re]

private theorem rationalPhase_nonzero (q : ℚ) : rationalPhase q ≠ 0 := by
  intro h
  simpa using congrArg Complex.re h

private theorem exists_regular_phase {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) (N : ℕ) :
    ∃ q : ℚ, ∀ t ∈ B.parameters,
      (rationalPhase q * (markedPencilRoot n t)^N).re = 0 → deriv (markedSlope n) t ≠ 0 := by
  let K := {t ∈ B.parameters | deriv (markedSlope n) t = 0}
  let Q (t : ℝ) : ℝ := ((markedPencilRoot n t)^N).re / ((markedPencilRoot n t)^N).im
  have hfin : (((↑) : ℚ → ℝ) ⁻¹' (Q '' K)).Finite :=
    ((B.finite_critical_parameters hn).image Q).preimage (Rat.cast_injective.injOn)
  obtain ⟨q, hq⟩ := hfin.exists_notMem
  refine ⟨q, fun t ht hz hcr => hq ?_⟩
  let a := (markedPencilRoot n t)^N
  have han : a ≠ 0 := pow_ne_zero _ (fun h => (im_marked_pos hn B ht).ne' (by rw [h]; simp))
  have he : a.re - (q : ℝ) * a.im = 0 := by
    simpa [a, rationalPhase, Complex.mul_re, Complex.mul_im] using hz
  have hai : a.im ≠ 0 := by
    intro hai
    apply han
    rw [hai, mul_zero, sub_zero] at he
    exact Complex.ext (by simpa using he) (by simpa using hai)
  have hEq : Q t = (q : ℝ) := (div_eq_iff hai).mpr (by linarith)
  exact ⟨t, ⟨ht, hcr⟩, hEq⟩

/-- The phase criterion upgrades a zero to a simple zero in the exact
pencil parameter, with no hypothesis on any return map. -/
theorem HeightBranch.readout_simple_of_regular_phase {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n)
    {N : ℕ} (hN : 1 ≤ N) {μ : ℂ} (hμ : μ ≠ 0) {t : ℝ} (ht : t ∈ B.parameters)
    (hz : (μ * (markedPencilRoot n t)^N).re = 0) (hs : deriv (markedSlope n) t ≠ 0) :
    deriv (fun x => (μ * (markedPencilRoot n x)^N).re) t ≠ 0 := by
  let a := markedPencilRoot n
  let U := markedSlope n
  let φ (x : ℝ) := (N : ℝ) * (Real.pi / 2 - Real.arctan (U x)) + μ.arg
  let m (x : ℝ) := ‖μ‖ * ‖a x‖^N
  have ha := B.markedRoot_analytic hn t ht
  have hAi : 0 < (a t).im := im_marked_pos hn B ht
  have hA : a t ≠ 0 := fun h => hAi.ne' (by rw [h]; simp)
  have hmp : 0 < m t := mul_pos (norm_pos_iff.mpr hμ) (pow_pos (norm_pos_iff.mpr hA) _)
  have hAe : ∀ᶠ x in 𝓝 t, 0 < (a x).im :=
    (Complex.continuous_im.continuousAt.comp ha.continuousAt) (Ioi_mem_nhds hAi)
  have hexp : (fun x => (μ * (a x)^N).re) =ᶠ[𝓝 t] fun x => m x * Real.cos (φ x) := by
    filter_upwards [hAe] with x hx
    rw [readout_eq_cos, Complex.arg_eq_pi_div_two_sub_arctan_of_im_pos hx]
    rfl
  have hc : Real.cos (φ t) = 0 :=
    (mul_eq_zero.mp (hexp.eq_of_nhds.symm.trans hz)).resolve_left hmp.ne'
  have hsin : Real.sin (φ t) ≠ 0 := by
    intro h
    have h' := Real.sin_sq_add_cos_sq (φ t)
    rw [h, hc] at h'
    norm_num at h'
  have hU := ((B.markedSlope_analytic hn) t ht).differentiableAt.hasDerivAt
  have harc := (Real.hasDerivAt_arctan (U t)).comp t hU
  have hph := (((hasDerivAt_const t (Real.pi / 2)).sub harc).const_mul (N : ℝ)).add_const μ.arg
  have hcos := (Real.hasDerivAt_cos (φ t)).comp t hph
  have ham : DifferentiableAt ℝ m t := by
    have hre := ((Complex.reCLM.analyticAt _).comp ha).differentiableAt
    have him := ((Complex.imCLM.analyticAt _).comp ha).differentiableAt
    have hsmooth : DifferentiableAt ℝ (fun x => Complex.normSq (a x)) t := by
      simp only [Complex.normSq_apply]
      exact (hre.mul hre).add (him.mul him)
    have hNe : Complex.normSq (a t) ≠ 0 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hA)
    have hd := hsmooth.sqrt hNe
    have hEq (x : ℝ) : √(Complex.normSq (a x)) = ‖a x‖ := by
      rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    have hd' : DifferentiableAt ℝ (fun x => ‖a x‖) t := by simpa only [hEq] using hd
    have hμc : DifferentiableAt ℝ (fun _ : ℝ => ‖μ‖) t := differentiableAt_const _
    exact hμc.mul (hd'.pow N)
  have hdprod := (ham.hasDerivAt.fun_mul hcos).deriv
  simp only [Function.comp_apply] at hdprod
  rw [hexp.deriv_eq, hdprod, hc, mul_zero, zero_add]
  have hNp : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hd : 1 / (1 + U t ^ 2) ≠ 0 := by positivity
  simp only [zero_sub]
  exact mul_ne_zero hmp.ne' (mul_ne_zero (neg_ne_zero.mpr hsin)
    (mul_ne_zero hNp (neg_ne_zero.mpr (mul_ne_zero hd hs))))

/-- The count (4.1) consists of simple zeros for one rational phase common to
all gaps. These are simple zeros of the limiting readout, not hyperbolic cycles. -/
theorem HeightBranch.exists_simple_crossings {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ (q : ℚ) (y : CrossingIndex n N → ℝ), Function.Injective (B.parameter ∘ y) ∧
      ∀ i, y i ∈ Ioo (poleHeight n i.1) (poleHeight n (i.1 + 1)) ∧
        B.parameter (y i) ∈ interior B.parameters ∧
        (rationalPhase q * (markedPencilRoot n (B.parameter (y i)))^N).re = 0 ∧
        deriv (fun x => (rationalPhase q * (markedPencilRoot n x)^N).re) (B.parameter (y i)) ≠ 0 := by
  obtain ⟨q, hq⟩ := exists_regular_phase hn B N
  obtain ⟨y, hinj, hy⟩ := B.exists_height_crossings hn N hN (rationalPhase q)
  refine ⟨q, y, hinj, fun i => ⟨(hy i).1, ?_, ?_, ?_⟩⟩
  all_goals
    have hy' : y i ∈ Ioo (poleHeight n 0) 1 :=
      ⟨(poleHeight_mem (show (i.1 : ℕ) < n by omega)).1.trans_lt (hy i).1.1,
        (hy i).1.2.trans_le (poleHeight_mem (show (i.1 : ℕ) + 1 < n by omega)).2⟩
    have hband : y i ∈ heightBand n := Ioo_subset_Icc_self hy'
    have ht : B.parameter (y i) ∈ B.parameters := mem_image_of_mem _ hband
    have hz : (rationalPhase q * (markedPencilRoot n (B.parameter (y i)))^N).re = 0 := by
      rw [B.markedPencilRoot_parameter hn hband]
      exact (hy i).2
  · exact B.parameter_mem_interior hn hy'
  · exact hz
  · exact B.readout_simple_of_regular_phase hn hN (rationalPhase_nonzero q) ht hz (hq _ ht hz)

end SingleResidueQuartic.Lower
