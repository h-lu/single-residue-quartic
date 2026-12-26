module

public import SingleResidueQuartic.AnalyticFlight
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Quantitative complex Picard flights

A bounded holomorphic field on a prescribed closed state tube produces an
actual full unit-time solution. The contraction is on the same closed
supremum-norm ball for every parameter. A local complex implicit-function
argument at each fixed point then proves holomorphic dependence on the
entire prescribed open parameter polydisk, without using a qualitative
small-parameter existence theorem.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Set Metric Filter ContinuousMap
open scoped Topology ContDiff Interval NNReal

/-- TauCeti's Volterra operator, with the same action and norm but complex
linearity. -/
def complexUnitIntegral : UnitPath ℂ →L[ℂ] UnitPath ℂ where
  toFun := ContinuousMap.unitIntervalIntegral
  map_add' := ContinuousMap.unitIntervalIntegral.map_add
  map_smul' c f := by
    apply ContinuousMap.ext
    intro t
    simp only [ContinuousMap.unitIntervalIntegral_apply, ContinuousMap.smul_apply,
      RingHom.id_apply]
    exact intervalIntegral.integral_smul c fun s ↦ f (projIcc 0 1 zero_le_one s)
  cont := ContinuousMap.unitIntervalIntegral.continuous

@[simp] theorem complexUnitIntegral_apply (f : UnitPath ℂ) (t : Icc (0 : ℝ) 1) :
    complexUnitIntegral f t = ∫ s in (0 : ℝ)..t, f.extend s :=
  ContinuousMap.unitIntervalIntegral_apply f t

theorem norm_complexUnitIntegral_apply_le (w : UnitPath ℂ) :
    ‖complexUnitIntegral w‖ ≤ ‖w‖ := by
  change ‖ContinuousMap.unitIntervalIntegral w‖ ≤ ‖w‖
  simpa only [one_mul] using ContinuousLinearMap.le_of_opNorm_le
    (ContinuousMap.unitIntervalIntegral (E := ℂ)) ContinuousMap.norm_unitIntervalIntegral_le_one w

/-- The parameter coordinates are (perturbation, initial state). The first
argument of the field is a prescribed complex-valued angle path. -/
def complexFlightDomain (a b : ℝ) : Set (ℂ × ℂ) := ball 0 a ×ˢ ball 0 b

theorem isOpen_complexFlightDomain (a b : ℝ) :
    IsOpen (complexFlightDomain a b) := isOpen_ball.prod isOpen_ball

private def pathArgumentsLinear :
    ((ℂ × ℂ) × UnitPath ℂ) →L[ℂ] UnitPath (ℂ × ℂ × ℂ) := by
  let L : ((ℂ × ℂ) × UnitPath ℂ) →ₗ[ℂ] UnitPath (ℂ × ℂ × ℂ) :=
    { toFun := fun q => ⟨fun t => (0,q.1.1,q.2 t), by fun_prop⟩
      map_add' := by intro p q; ext t <;> simp
      map_smul' := by intro c q; ext t <;> simp }
  apply LinearMap.mkContinuous L 1
  intro q
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg q)).2
  intro t
  change max ‖(0 : ℂ)‖ (max ‖q.1.1‖ ‖q.2 t‖) ≤ ‖q‖
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le (by simp) (max_le ((le_max_left _ _).trans (le_max_left _ _))
    ((norm_coe_le_norm _ _).trans (le_max_right _ _)))

def pathArguments (θ : UnitPath ℂ) (q : (ℂ × ℂ) × UnitPath ℂ) :
    UnitPath (ℂ × ℂ × ℂ) :=
  ⟨fun t => (θ t, q.1.1, q.2 t), by fun_prop⟩

theorem pathArguments_contDiff (θ : UnitPath ℂ) :
    ContDiff ℂ 1 (pathArguments θ) := by
  have heq : pathArguments θ = fun q =>
      (⟨fun t => (θ t, (0 : ℂ), (0 : ℂ)), by fun_prop⟩ :
        UnitPath (ℂ × ℂ × ℂ)) + pathArgumentsLinear q := by
    funext q
    ext t <;> simp [pathArguments, pathArgumentsLinear]
  rw [heq]
  exact contDiff_const.add pathArgumentsLinear.contDiff

def complexPathField (F : ℂ × ℂ × ℂ → ℂ) (θ : UnitPath ℂ)
    (q : (ℂ × ℂ) × UnitPath ℂ) : UnitPath ℂ :=
  ContinuousMap.mkD (fun t => F (pathArguments θ q t)) 0

theorem complexPathField_apply {F : ℂ × ℂ × ℂ → ℂ} {θ : UnitPath ℂ}
    {q : (ℂ × ℂ) × UnitPath ℂ}
    (hF : ∀ t, AnalyticAt ℂ F (θ t, q.1.1, q.2 t)) (t : Icc (0 : ℝ) 1) :
    complexPathField F θ q t = F (θ t, q.1.1, q.2 t) := by
  unfold complexPathField
  refine ContinuousMap.mkD_apply_of_continuous ?_
  apply continuous_iff_continuousAt.2
  intro s
  exact (hF s).continuousAt.comp_of_eq (pathArguments θ q).continuous.continuousAt rfl

theorem complexPathField_contDiffAt {F : ℂ × ℂ × ℂ → ℂ} {θ : UnitPath ℂ}
    {q : (ℂ × ℂ) × UnitPath ℂ}
    (hF : ∀ t, AnalyticAt ℂ F (θ t, q.1.1, q.2 t)) :
    ContDiffAt ℂ 1 (complexPathField F θ) q := by
  let U := {z | AnalyticAt ℂ F z}
  have hopen : IsOpen U := isOpen_analyticAt ℂ F
  have hU : AnalyticOnNhd ℂ F U := fun _ h => h
  have hC : ContDiffOn ℂ 1 F U := hU.contDiffOn_of_completeSpace
  have h := ContinuousMap.contDiffAt_mkD_comp (𝕜 := ℂ) 1 hopen hC
    (g := pathArguments θ q) (fun t => hF t) 0
  exact h.comp q (pathArguments_contDiff θ).contDiffAt

/-- The Picard step includes the angle duration (or any constant scale) c,
and the unscaled quotient F. -/
def complexPicardStep (F : ℂ × ℂ × ℂ → ℂ) (θ : UnitPath ℂ) (c : ℂ)
    (q : (ℂ × ℂ) × UnitPath ℂ) : UnitPath ℂ :=
  ContinuousMap.const _ q.1.2 + (c*q.1.1) • complexUnitIntegral (complexPathField F θ q)

theorem complexPicardStep_contDiffAt {F : ℂ × ℂ × ℂ → ℂ} {θ : UnitPath ℂ} {c : ℂ}
    {q : (ℂ × ℂ) × UnitPath ℂ}
    (hF : ∀ t, AnalyticAt ℂ F (θ t, q.1.1, q.2 t)) :
    ContDiffAt ℂ 1 (complexPicardStep F θ c) q := by
  have h₀ : ContDiffAt ℂ 1 (fun q : (ℂ × ℂ) × UnitPath ℂ =>
      ContinuousMap.const (Icc (0 : ℝ) 1) q.1.2) q := by
    let C : ℂ →L[ℂ] UnitPath ℂ := ContinuousLinearMap.const ℂ _
    have ha : ContDiff ℂ 1 (fun q : (ℂ × ℂ) × UnitPath ℂ => q.1.2) :=
      contDiff_snd.comp contDiff_fst
    exact C.contDiff.contDiffAt.comp q ha.contDiffAt
  have h₁ : ContDiffAt ℂ 1 (fun q : (ℂ × ℂ) × UnitPath ℂ => c*q.1.1) q := by
    fun_prop
  exact h₀.add (h₁.smul (complexUnitIntegral.contDiff.contDiffAt.comp q
    (complexPathField_contDiffAt hF)))

/-- Cauchy's estimate and the mean-value inequality give one state Lipschitz
constant on a smaller closed disk, without imposing a new derivative
hypothesis on the field. -/
theorem norm_sub_le_of_analytic_disk {f : ℂ → ℂ} {r s B : ℝ}
    (_hs : 0 ≤ s) (hsr : s < r)
    (hf : ∀ z, ‖z‖ ≤ r → AnalyticAt ℂ f z)
    (hB : ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ B)
    {z w : ℂ} (hz : ‖z‖ ≤ s) (hw : ‖w‖ ≤ s) :
    ‖f z-f w‖ ≤ (B/(r-s))*‖z-w‖ := by
  have hdiff (v : ℂ) (hv : v ∈ closedBall (0 : ℂ) s) : DifferentiableAt ℂ f v :=
    (hf v ((by simpa only [mem_closedBall, dist_zero_right] using hv : ‖v‖ ≤ s).trans hsr.le)).differentiableAt
  have hder (v : ℂ) (hv : v ∈ closedBall (0 : ℂ) s) :
      ‖deriv f v‖ ≤ B/(r-s) := by
    have hv' : ‖v‖ ≤ s := by simpa only [mem_closedBall, dist_zero_right] using hv
    have hsub : closedBall v (r-s) ⊆ closedBall 0 r := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm] at hy
      rw [mem_closedBall, dist_zero_right]
      have ht := norm_le_insert' y v
      linarith
    have hdiff' : DifferentiableOn ℂ f (closedBall v (r-s)) := by
      intro y hy
      exact (hf y (by simpa only [mem_closedBall, dist_zero_right] using hsub hy)).differentiableAt.differentiableWithinAt
    have hcl : DiffContOnCl ℂ f (ball v (r-s)) :=
      hdiff'.diffContOnCl_ball Subset.rfl
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (sub_pos.mpr hsr) hcl
      (fun y hy => hB y (by simpa only [mem_closedBall, dist_zero_right] using hsub (sphere_subset_closedBall hy)))
  exact (convex_closedBall (0 : ℂ) s).norm_image_sub_le_of_norm_deriv_le
    hdiff hder (by simpa only [mem_closedBall,dist_zero_right] using hw)
      (by simpa only [mem_closedBall,dist_zero_right] using hz)

/-- A path satisfying the Picard equation solves the differential equation,
including the two one-sided derivatives at the endpoints. -/
theorem solution_of_complexPicardStep {F : ℂ × ℂ × ℂ → ℂ}
    {θ : UnitPath ℂ} {c : ℂ} {p : ℂ × ℂ} {w : UnitPath ℂ}
    (hF : ∀ t, AnalyticAt ℂ F (θ t,p.1,w t))
    (hfix : complexPicardStep F θ c (p,w) = w) :
    w.extend 0 = p.2 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt w.extend (c*p.1*F (θ.extend t,p.1,w.extend t)) (Icc 0 1) t := by
  let g := complexPathField F θ (p,w)
  have hg (t : ℝ) : g.extend t = F (θ.extend t,p.1,w.extend t) :=
    complexPathField_apply hF _
  have heq : EqOn w.extend (fun t => p.2 + (c*p.1) * (∫ s in 0..t, g.extend s)) (Icc 0 1) := by
    intro t ht
    rw [w.extend_of_mem ht, ← congrArg (fun f : UnitPath ℂ => f ⟨t,ht⟩) hfix]
    simp [complexPicardStep, g, smul_eq_mul]
  refine ⟨by simpa using heq (x := 0) (by simp), ?_⟩
  intro t ht
  rw [← hg t]
  exact (((g.continuous_extend.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul
    (c*p.1)).const_add p.2).hasDerivWithinAt.congr_of_mem heq ht

/-- Volterra integration preserves real-valued paths in the complex
Banach space. -/
theorem complexUnitIntegral_im_eq_zero (w : UnitPath ℂ)
    (hw : ∀ t, (w t).im = 0) (t : Icc (0 : ℝ) 1) :
    (complexUnitIntegral w t).im = 0 := by
  rw [complexUnitIntegral_apply]
  have hi := Complex.imCLM.intervalIntegral_comp_comm (a := 0) (b := (t : ℝ))
    (w.continuous_extend.intervalIntegrable (μ := MeasureTheory.volume) 0 (t : ℝ))
  change (∫ s in 0..(t : ℝ), (w.extend s).im) = (∫ s in 0..(t : ℝ), w.extend s).im at hi
  rw [← hi]
  simp only [UnitPath.extend, hw, intervalIntegral.integral_zero]

section Quantitative

variable {F : ℂ × ℂ × ℂ → ℂ} {θ : UnitPath ℂ} {c : ℂ}
variable {a b s r B : ℝ}

theorem pathField_bound
    (hF : ∀ t l u, ‖l‖ ≤ a → ‖u‖ ≤ r → AnalyticAt ℂ F (θ t,l,u))
    (hB : ∀ t l u, ‖l‖ ≤ a → ‖u‖ ≤ r → ‖F (θ t,l,u)‖ ≤ B)
    (hB₀ : 0 ≤ B) {p : ℂ × ℂ} {w : UnitPath ℂ}
    (hp : ‖p.1‖ ≤ a) (hw : ‖w‖ ≤ r) :
    ‖complexPathField F θ (p,w)‖ ≤ B := by
  apply (ContinuousMap.norm_le _ hB₀).2
  intro t
  rw [complexPathField_apply (fun t => hF t _ _ hp ((norm_coe_le_norm w t).trans hw))]
  exact hB t _ _ hp ((norm_coe_le_norm w t).trans hw)

theorem picardStep_bound (ha : 0 ≤ a) (hB₀ : 0 ≤ B) (hsr : s < r)
    (hF : ∀ t l u, ‖l‖ ≤ a → ‖u‖ ≤ r → AnalyticAt ℂ F (θ t,l,u))
    (hB : ∀ t l u, ‖l‖ ≤ a → ‖u‖ ≤ r → ‖F (θ t,l,u)‖ ≤ B)
    {p : ℂ × ℂ} (hp : p ∈ complexFlightDomain a b) {w : UnitPath ℂ} (hw : ‖w‖ ≤ s) :
    ‖complexPicardStep F θ c (p,w)‖ ≤ ‖p.2‖ + ‖c‖*a*B := by
  have hpa : ‖p.1‖ ≤ a := (by simpa only [complexFlightDomain,mem_prod,mem_ball,dist_zero_right] using hp.1 :
    ‖p.1‖ < a).le
  calc
    ‖complexPicardStep F θ c (p,w)‖ ≤
      ‖ContinuousMap.const (Icc (0 : ℝ) 1) p.2‖ +
        ‖(c*p.1) • complexUnitIntegral (complexPathField F θ (p,w))‖ :=
      norm_add_le ..
    _ ≤ _ := by
      have hc : ‖ContinuousMap.const (Icc (0 : ℝ) 1) p.2‖ ≤ ‖p.2‖ :=
        (ContinuousMap.norm_le _ (norm_nonneg _)).2 (fun _ => le_rfl)
      rw [norm_smul, norm_mul]
      gcongr
      exact (norm_complexUnitIntegral_apply_le _).trans
        (pathField_bound hF hB hB₀ hpa (hw.trans hsr.le))

theorem picardStep_lipschitz (hs : 0 ≤ s) (hsr : s < r) (hB₀ : 0 ≤ B)
    (hF : ∀ t l u, ‖l‖ ≤ a → ‖u‖ ≤ r → AnalyticAt ℂ F (θ t,l,u))
    (hB : ∀ t l u, ‖l‖ ≤ a → ‖u‖ ≤ r → ‖F (θ t,l,u)‖ ≤ B)
    {p : ℂ × ℂ} (hp : ‖p.1‖ ≤ a) {w v : UnitPath ℂ}
    (hw : ‖w‖ ≤ s) (hv : ‖v‖ ≤ s) :
    ‖complexPicardStep F θ c (p,w)-complexPicardStep F θ c (p,v)‖ ≤
      (‖c‖*a*(B/(r-s)))*‖w-v‖ := by
  have hwr (t : Icc (0 : ℝ) 1) := (norm_coe_le_norm w t).trans (hw.trans hsr.le)
  have hvr (t : Icc (0 : ℝ) 1) := (norm_coe_le_norm v t).trans (hv.trans hsr.le)
  have hL : 0 ≤ B/(r-s) := div_nonneg hB₀ (sub_nonneg.mpr hsr.le)
  have hdiff : ‖complexPathField F θ (p,w)-complexPathField F θ (p,v)‖ ≤
      (B/(r-s))*‖w-v‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hL (norm_nonneg _))).2
    intro t
    rw [ContinuousMap.sub_apply,
      complexPathField_apply (fun t => hF t _ _ hp (hwr t)),
      complexPathField_apply (fun t => hF t _ _ hp (hvr t))]
    have hf (u : ℂ) (hu : ‖u‖ ≤ r) :
        AnalyticAt ℂ (fun z => F (θ t,p.1,z)) u :=
      (hF t _ u hp hu).fun_comp_of_eq
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
    refine (norm_sub_le_of_analytic_disk hs hsr hf (hB t p.1 · hp ·)
      ((norm_coe_le_norm w t).trans hw) ((norm_coe_le_norm v t).trans hv)).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_coe_le_norm (w-v) t) hL
  simp only [complexPicardStep, add_sub_add_left_eq_sub]
  have heq :
      (c*p.1) • complexUnitIntegral (complexPathField F θ (p,w)) -
        (c*p.1) • complexUnitIntegral (complexPathField F θ (p,v)) =
      (c*p.1) • (complexUnitIntegral (complexPathField F θ (p,w)) -
        complexUnitIntegral (complexPathField F θ (p,v))) := (smul_sub _ _ _).symm
  rw [heq, ← map_sub, norm_smul, norm_mul]
  calc
    _ ≤ (‖c‖*a)*((B/(r-s))*‖w-v‖) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
        ((norm_complexUnitIntegral_apply_le _).trans hdiff) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hp))
    _ = _ := by ring

set_option maxHeartbeats 650000 in
/-- Exact quantitative, holomorphic dependence for the nonautonomous
complex state equation. The hypotheses concern only the field, tube and
explicit contraction constants; no solution is assumed. The strict
invariance margin makes the local implicit solution coincide with the
unique global-in-unit-time fixed point. -/
theorem exists_quantitative_complexFlight
    (ha : 0 < a) (hb : 0 < b) (hB₀ : 0 ≤ B)
    (hmargin : b + ‖c‖*a*B < s) (hsr : s < r)
    (hcontract : ‖c‖*a*(B/(r-s)) < 1)
    (hF : ∀ t l u, ‖l‖ ≤ a → ‖u‖ ≤ r → AnalyticAt ℂ F (θ t,l,u))
    (hB : ∀ t l u, ‖l‖ ≤ a → ‖u‖ ≤ r → ‖F (θ t,l,u)‖ ≤ B) :
    ∃ w : ℂ × ℂ → UnitPath ℂ, AnalyticOnNhd ℂ w (complexFlightDomain a b) ∧
      ∀ p ∈ complexFlightDomain a b, ‖w p‖ < s ∧
        complexPicardStep F θ c (p,w p) = w p ∧
        ∀ v : UnitPath ℂ, ‖v‖ ≤ s → complexPicardStep F θ c (p,v) = v → v = w p := by
  classical
  have hs : 0 < s := lt_of_lt_of_le (add_pos_of_pos_of_nonneg hb (by positivity)) hmargin.le
  let K : ℝ≥0 := ⟨‖c‖*a*(B/(r-s)), by positivity⟩
  let A := closedBall (0 : UnitPath ℂ) s
  have hA : ∀ w : UnitPath ℂ, w ∈ A ↔ ‖w‖ ≤ s := by
    intro w
    simp [A, mem_closedBall, dist_zero_right]
  have hpA (p : ℂ × ℂ) (hp : p ∈ complexFlightDomain a b) : ‖p.1‖ ≤ a := by
    exact (by simpa only [mem_ball,dist_zero_right] using hp.1 : ‖p.1‖ < a).le
  have hpB (p : ℂ × ℂ) (hp : p ∈ complexFlightDomain a b) : ‖p.2‖ < b := by
    simpa only [mem_ball,dist_zero_right] using hp.2
  have hstep (p : ℂ × ℂ) (hp : p ∈ complexFlightDomain a b)
      (w : UnitPath ℂ) (hw : ‖w‖ ≤ s) : ‖complexPicardStep F θ c (p,w)‖ < s :=
    (picardStep_bound ha.le hB₀ hsr hF hB hp hw).trans_lt
      (by linarith [hpB p hp])
  let _ : CompleteSpace A := isClosed_closedBall.completeSpace_coe
  let _ : Nonempty A := ⟨⟨0, (hA 0).mpr (by simpa using hs.le)⟩⟩
  let step (p : ℂ × ℂ) (hp : p ∈ complexFlightDomain a b) (v : A) : A :=
    ⟨complexPicardStep F θ c (p,v), (hA _).mpr (hstep p hp v (hA _ |>.mp v.2)).le⟩
  have hcon (p : ℂ × ℂ) (hp : p ∈ complexFlightDomain a b) :
      ContractingWith K (step p hp) := by
    refine ⟨hcontract, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    change dist (complexPicardStep F θ c (p,(v : UnitPath ℂ)))
      (complexPicardStep F θ c (p,(w : UnitPath ℂ))) ≤
      (K : ℝ)*dist (v : UnitPath ℂ) (w : UnitPath ℂ)
    simp only [dist_eq_norm]
    exact picardStep_lipschitz hs.le hsr hB₀ hF hB (hpA p hp) ((hA _).mp v.2) ((hA _).mp w.2)
  let w (p : ℂ × ℂ) : UnitPath ℂ :=
    if hp : p ∈ complexFlightDomain a b then
      (((hcon p hp).fixedPoint (step p hp) : A) : UnitPath ℂ)
    else 0
  have hsol (p : ℂ × ℂ) (hp : p ∈ complexFlightDomain a b) :
      ‖w p‖ < s ∧ complexPicardStep F θ c (p,w p) = w p ∧
      ∀ v : UnitPath ℂ, ‖v‖ ≤ s → complexPicardStep F θ c (p,v) = v → v = w p := by
    dsimp only [w]
    rw [dite_eq_left hp]
    let z := (hcon p hp).fixedPoint (step p hp)
    have hfix := (hcon p hp).fixedPoint_isFixedPt
    change step p hp z = z at hfix
    have heq : complexPicardStep F θ c (p,(z : UnitPath ℂ)) = z :=
      congrArg Subtype.val hfix
    refine ⟨heq ▸ hstep p hp z ((hA _).mp z.2), heq, ?_⟩
    intro v hv he
    let v' : A := ⟨v,(hA _).mpr hv⟩
    have hv' : Function.IsFixedPt (step p hp) v' := Subtype.ext he
    exact congrArg Subtype.val ((hcon p hp).fixedPoint_unique hv')
  refine ⟨w, ?_, hsol⟩
  apply DifferentiableOn.analyticOnNhd_of_finiteDimensional _ (isOpen_complexFlightDomain a b)
  intro p hp
  let q := (p, w p)
  let P := complexPicardStep F θ c
  let R := fun q : (ℂ × ℂ) × UnitPath ℂ => q.2-P q
  have hw := (hsol p hp).1
  have hP : ContDiffAt ℂ 1 P q := complexPicardStep_contDiffAt
    (fun t => hF t _ _ (hpA p hp) ((norm_coe_le_norm _ _).trans ((hw.le).trans hsr.le)))
  have hR : ContDiffAt ℂ 1 R q := contDiff_snd.contDiffAt.sub hP
  have hR0 : R q = 0 := sub_eq_zero.mpr (hsol p hp).2.1.symm
  let D := fderiv ℂ (fun v => P (p,v)) (w p)
  have hD : ‖D‖ ≤ (K : ℝ) := by
    apply norm_fderiv_le_of_lip' ℂ K.coe_nonneg
    have hball : ball (0 : UnitPath ℂ) s ∈ 𝓝 (w p) :=
      isOpen_ball.mem_nhds (by simpa only [mem_ball,dist_zero_right] using hw)
    filter_upwards [hball] with v hv
    exact picardStep_lipschitz hs.le hsr hB₀ hF hB (hpA p hp)
      (by have : ‖v‖ < s := by simpa only [mem_ball,dist_zero_right] using hv
          exact this.le) hw.le
  have hPd : HasFDerivAt (fun v => P (p,v)) D (w p) :=
    ((hP.differentiableAt (by simp)).comp (w p)
      (hasFDerivAt_prodMk_right p (w p)).differentiableAt).hasFDerivAt
  have hRd : HasFDerivAt (fun v => R (p,v)) (1-D) (w p) :=
    (hasFDerivAt_id (w p)).sub hPd
  have hpart := ((hR.differentiableAt (by simp)).hasFDerivAt.comp (w p)
    (hasFDerivAt_prodMk_right p (w p))).unique hRd
  have hinv : (fderiv ℂ R q ∘L ContinuousLinearMap.inr ℂ (ℂ × ℂ) (UnitPath ℂ)).IsInvertible := by
    rw [hpart]
    have hD' : ‖D‖ < 1 := hD.trans_lt hcontract
    obtain ⟨U,hU⟩ := isUnit_one_sub_of_norm_lt_one (R := UnitPath ℂ →L[ℂ] UnitPath ℂ) (x := D) hD'
    exact ⟨ContinuousLinearEquiv.ofUnit U, hU⟩
  let v := hR.implicitFunction (by simp) hinv
  have hv : ContDiffAt ℂ 1 v p := hR.contDiffAt_implicitFunction (by simp) hinv
  have hv0 : v p = w p := hR.implicitFunction_apply_self (by simp) hinv
  have hvEq : ∀ᶠ z in 𝓝 p, R (z,v z) = 0 := by
    simpa only [v,hR0] using hR.eventually_apply_implicitFunction (by simp) hinv
  have hvBound : ∀ᶠ z in 𝓝 p, ‖v z‖ < s :=
    (hv.continuousAt.norm).eventually (gt_mem_nhds (show ‖v p‖ < s by rw [hv0]; exact hw))
  have hEq : v =ᶠ[𝓝 p] w := by
    filter_upwards [hvEq,hvBound,(isOpen_complexFlightDomain a b).mem_nhds hp]
      with z hz hbound hdom
    exact (hsol z hdom).2.2 (v z) hbound.le (sub_eq_zero.mp hz).symm
  exact ((hv.differentiableAt (by simp)).congr_of_eventuallyEq hEq.symm).differentiableWithinAt

/-- A real parameter, real launch, and a field real on the real state line
produce a real trajectory. This is an invariant-subspace argument using
the same strict Picard contraction, not an assumed real solution. -/
theorem complexPicard_fixed_real (hs : 0 ≤ s) (hsr : s < r) (hB₀ : 0 ≤ B)
    (hcontract : ‖c‖*a*(B/(r-s)) < 1)
    (hF : ∀ t l u, ‖l‖ ≤ a → ‖u‖ ≤ r → AnalyticAt ℂ F (θ t,l,u))
    (hB : ∀ t l u, ‖l‖ ≤ a → ‖u‖ ≤ r → ‖F (θ t,l,u)‖ ≤ B)
    {p : ℂ × ℂ} (hp : ‖p.1‖ ≤ a) (hc : c.im = 0)
    (hl : p.1.im = 0) (hu : p.2.im = 0)
    (hreal : ∀ t u, ‖u‖ ≤ r → u.im = 0 → (F (θ t,p.1,u)).im = 0)
    {w : UnitPath ℂ} (hw : ‖w‖ ≤ s) (hfix : complexPicardStep F θ c (p,w) = w) :
    ∀ t, (w t).im = 0 := by
  let v : UnitPath ℂ := ⟨fun t => ((w t).re : ℂ), by fun_prop⟩
  have hv : ‖v‖ ≤ ‖w‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro t
    change ‖((w t).re : ℂ)‖ ≤ ‖w‖
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm (w t)).trans (norm_coe_le_norm _ _)
  have hvF (t : Icc (0 : ℝ) 1) : ‖v t‖ ≤ r :=
    (norm_coe_le_norm v t).trans (hv.trans (hw.trans hsr.le))
  have hV (t : Icc (0 : ℝ) 1) :
      (complexPathField F θ (p,v) t).im = 0 := by
    rw [complexPathField_apply (fun z => hF z _ _ hp (hvF z))]
    exact hreal t _ (hvF t) (Complex.ofReal_im _)
  have hP (t : Icc (0 : ℝ) 1) : (complexPicardStep F θ c (p,v) t).im = 0 := by
    simp only [complexPicardStep, ContinuousMap.add_apply, ContinuousMap.const_apply,
      ContinuousMap.smul_apply, smul_eq_mul, Complex.add_im, Complex.mul_im, hc, hl, hu,
      complexUnitIntegral_im_eq_zero _ hV t, mul_zero, zero_mul, add_zero]
  have hdist : ‖w-v‖ ≤ ‖complexPicardStep F θ c (p,w)-complexPicardStep F θ c (p,v)‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro t
    rw [ContinuousMap.sub_apply]
    change ‖w t-((w t).re : ℂ)‖ ≤ _
    have he : w t-((w t).re : ℂ) = ((w t).im : ℂ)*Complex.I := by
      apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
    rw [he, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have him := Complex.abs_im_le_norm (complexPicardStep F θ c (p,w) t -
      complexPicardStep F θ c (p,v) t)
    rw [Complex.sub_im,hP,sub_zero] at him
    calc
      _ = |(complexPicardStep F θ c (p,w) t).im| := by rw [hfix]
      _ ≤ _ := him.trans (by
        simpa only [ContinuousMap.sub_apply] using
          (norm_coe_le_norm (complexPicardStep F θ c (p,w)-complexPicardStep F θ c (p,v)) t))
  have hcon := picardStep_lipschitz (c := c) hs hsr hB₀ hF hB hp hw (hv.trans hw)
  have hz : ‖w-v‖ = 0 := by
    by_contra hn
    have hpos : 0 < ‖w-v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    have ht := mul_lt_mul_of_pos_right hcontract hpos
    rw [one_mul] at ht
    exact ht.not_ge (hdist.trans hcon)
  have heq : w = v := sub_eq_zero.mp (norm_eq_zero.mp hz)
  intro t
  rw [heq]
  exact Complex.ofReal_im _

end Quantitative

end SingleResidueQuartic
