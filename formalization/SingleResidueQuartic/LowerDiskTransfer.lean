module

public import SingleResidueQuartic.LowerCleared
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Stability of a single genuine marked pole on a closed disk

Rouché controls all roots in the disk, including potential new poles
from its center. The analytic implicit root theorem supplies the local
mark, and uniqueness identifies those local functions on overlaps.
The compact-slice lemmas also control the derivatives of the residues.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open Set Filter Metric Polynomial
open scoped Topology Polynomial

/-- A single simple denominator root strictly inside the unit circle,
with a genuine numerator and no other zero on the closed disk. -/
structure DiskMark (A B : ℂ[X]) (z : ℂ) : Prop where
  inside : ‖z‖ < 1
  notCenter : z ≠ 0
  zero : B.eval z = 0
  simple : B.derivative.eval z ≠ 0
  numerator_ne_zero : A.eval z ≠ 0
  unique : ∀ w : ℂ, ‖w‖ ≤ 1 → B.eval w = 0 → w = z

theorem DiskMark.center_ne_zero {A B : ℂ[X]} {z : ℂ} (h : DiskMark A B z) :
    B.eval 0 ≠ 0 :=
  fun h0 => h.notCenter ((h.unique 0 (by simp) h0).symm)

theorem DiskMark.boundary_ne_zero {A B : ℂ[X]} {z : ℂ} (h : DiskMark A B z)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) : B.eval w ≠ 0 := by
  rw [mem_sphere, dist_zero_right] at hw
  intro h0
  have he := h.unique w hw.le h0
  exact h.inside.ne (he ▸ hw)

private theorem analytic_eval (p : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (fun w => p.eval w) z :=
  AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p z (Set.mem_univ z)

/-- Rouché on the *whole* disk. An interior root of the perturbed
denominator must be the only root of that denominator in the closed disk. -/
theorem DiskMark.unique_of_rouche {A B C : ℂ[X]} {z w : ℂ} (h : DiskMark A B z)
    (small : ∀ u ∈ sphere (0 : ℂ) 1, ‖B.eval u - C.eval u‖ < ‖B.eval u‖)
    (hw : ‖w‖ < 1) (hC : C.eval w = 0) :
    ∀ v : ℂ, ‖v‖ ≤ 1 → C.eval v = 0 → v = w := by
  have hB : AnalyticOnNhd ℂ (fun u => B.eval u) (closedBall (0 : ℂ) 1) := fun u _ => analytic_eval B u
  have hC' : AnalyticOnNhd ℂ (fun u => C.eval u) (closedBall (0 : ℂ) 1) := fun u _ => analytic_eval C u
  have hboundary (u : ℂ) (hu : u ∈ sphere (0 : ℂ) 1) : C.eval u ≠ 0 := by
    intro he
    simpa [he] using small u hu
  have hzball : z ∈ ball (0 : ℂ) 1 := by simpa only [mem_ball, dist_zero_right] using h.inside
  have hord : analyticOrderAt (fun u => B.eval u) z = 1 :=
    (analytic_eval B z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero h.zero
      (by rw [(B.hasDerivAt z).deriv]; exact h.simple)
  have hM := hB.zeroMultiset_eq_replicate hzball (d := 1) (by simpa using hord)
    (fun u hu ne h0 => ne (h.unique u (by simpa only [mem_ball, dist_zero_right] using (mem_ball.mp hu).le) h0))
  have hc := TauCeti.rouche hB hC' small
  rw [← hB.card_zeroMultiset, ← hC'.card_zeroMultiset, hM, Multiset.card_replicate] at hc
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc.symm
  have hw' : w ∈ AnalyticOnNhd.zeroMultiset (fun u => C.eval u) (ball 0 1) :=
    (hC'.mem_zeroMultiset_iff hboundary).mpr ⟨by simpa only [mem_ball, dist_zero_right] using hw, hC⟩
  intro v hv h0
  have hv' : ‖v‖ < 1 := by
    refine lt_of_le_of_ne hv (fun he => hboundary v (by simpa only [mem_sphere, dist_zero_right] using he) h0)
  have hmem := (hC'.mem_zeroMultiset_iff hboundary).mpr
    ⟨show v ∈ ball 0 1 by simpa only [mem_ball, dist_zero_right] using hv', h0⟩
  rw [ha, Multiset.mem_singleton] at hw' hmem
  exact hmem.trans hw'.symm

/-- The marked root is selected by the closed-disk condition, with an
irrelevant default outside the good parameter set. -/
def diskRoot (A B : ℂ[X]) : ℂ := by
  classical
  exact if h : ∃ z, DiskMark A B z then h.choose else 0

theorem diskRoot_eq {A B : ℂ[X]} {z : ℂ} (h : DiskMark A B z) : diskRoot A B = z := by
  classical
  have hex : ∃ z, DiskMark A B z := ⟨z,h⟩
  rw [diskRoot, dite_eq_left hex]
  exact h.unique _ hex.choose_spec.inside.le hex.choose_spec.zero

theorem diskRoot_spec {A B : ℂ[X]} {z : ℂ} (h : DiskMark A B z) : DiskMark A B (diskRoot A B) := by
  rwa [diskRoot_eq h]

section Family
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
variable {A B : P → ℂ[X]}

/-- The polynomial derivative in the disk variable is jointly analytic
whenever the evaluation family is jointly analytic. -/
theorem analyticAt_polynomial_partial
    (hB : ∀ q : P × ℂ, AnalyticAt ℂ (fun v : P × ℂ => (B v.1).eval v.2) q)
    (q : P × ℂ) :
    AnalyticAt ℂ (fun v : P × ℂ => (B v.1).derivative.eval v.2) q := by
  let F := fun v : P × ℂ => (B v.1).eval v.2
  have eq (v : P × ℂ) : (B v.1).derivative.eval v.2 = fderiv ℂ F v (0,1) := by
    have h := ((hB v).differentiableAt.hasFDerivAt.comp v.2 (hasFDerivAt_prodMk_right v.1 v.2)).hasDerivAt
    exact (B v.1).hasDerivAt v.2 |>.unique h
  simp_rw [eq]
  exact ((ContinuousLinearMap.apply ℂ ℂ ((0:P),(1:ℂ))).analyticAt _).comp (hB q).fderiv

/-- At any good parameter the entire marked disk persists on a
neighborhood, and the canonical selection is analytic there. -/
theorem diskRoot_analytic_persist [CompleteSpace P]
    (hA : ∀ q : P × ℂ, AnalyticAt ℂ (fun v : P × ℂ => (A v.1).eval v.2) q)
    (hB : ∀ q : P × ℂ, AnalyticAt ℂ (fun v : P × ℂ => (B v.1).eval v.2) q)
    {p : P} {z : ℂ} (hm : DiskMark (A p) (B p) z) :
    AnalyticAt ℂ (fun q => diskRoot (A q) (B q)) p ∧
      ∀ᶠ q in 𝓝 p, DiskMark (A q) (B q) (diskRoot (A q) (B q)) := by
  obtain ⟨g, hg, hgz, hg0, _⟩ := (hB (p,z)).exists_analyticAt_eventually_eq_zero_iff hm.zero
    (by change deriv (fun u => (B p).eval u) z ≠ 0
        rw [((B p).hasDerivAt z).deriv]
        exact hm.simple)
  change AnalyticAt ℂ g p at hg
  change g p = z at hgz
  change ∀ᶠ w in 𝓝 p, (B w).eval (g w) = 0 at hg0
  have hcont : Tendsto (fun q => (q,g q)) (𝓝 p) (𝓝 (p,z)) := by
    rw [← hgz]
    exact (continuousAt_id.prodMk hg.continuousAt).tendsto
  have hi : ∀ᶠ q in 𝓝 p, ‖g q‖ < 1 :=
    hg.continuousAt.norm.eventually_lt continuousAt_const (by rw [hgz]; exact hm.inside)
  have hc : ∀ᶠ q in 𝓝 p, g q ≠ 0 :=
    hg.continuousAt.eventually_ne (by rw [hgz]; exact hm.notCenter)
  have hn := hcont.eventually ((hA (p,z)).continuousAt.eventually_ne hm.numerator_ne_zero)
  have hd := hcont.eventually ((analyticAt_polynomial_partial hB (p,z)).continuousAt.eventually_ne hm.simple)
  have hr : ∀ᶠ q in 𝓝 p, ∀ u ∈ sphere (0 : ℂ) 1, ‖(B p).eval u - (B q).eval u‖ < ‖(B p).eval u‖ := by
    apply (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually
    intro u hu
    have hbase : ContinuousAt (fun v : P × ℂ => (B p).eval v.2) (p,u) := by
      have hs : ContinuousAt (Prod.snd : P × ℂ → ℂ) (p,u) := continuous_snd.continuousAt
      exact (analytic_eval (B p) ((p,u).2)).continuousAt.comp hs
    exact ((hbase.sub (hB (p,u)).continuousAt).norm.eventually_lt hbase.norm
      (by simpa using norm_pos_iff.mpr (hm.boundary_ne_zero hu)))
  have good : ∀ᶠ q in 𝓝 p, DiskMark (A q) (B q) (g q) := by
    filter_upwards [hi,hc,hg0,hn,hd,hr] with q qi qc qz qn qd qr
    exact ⟨qi,qc,qz,qd,qn,hm.unique_of_rouche qr qi qz⟩
  exact ⟨hg.congr (good.mono fun _ h => (diskRoot_eq h).symm),
    good.mono fun _ h => diskRoot_spec h⟩

end Family

/-- Uniform convergence of a jointly continuous function along a compact
slice. Adapted from Waterdrop.CompactBranch.uniform_slice. -/
theorem uniform_slice {P T E : Type*} [TopologicalSpace P] [TopologicalSpace T] [PseudoMetricSpace E]
    {p : P} {K : Set T} (hK : IsCompact K) {f : P × T → E}
    (h : ∀ t ∈ K, ContinuousAt f (p,t)) :
    TendstoUniformlyOn (fun q t => f (q,t)) (fun t => f (p,t)) (𝓝 p) K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  apply hK.eventually_forall_of_forall_eventually
  intro t ht
  have slice : ContinuousAt (fun q : P × T => f (p,q.2)) (p,t) :=
    (h t ht).comp (f := fun q : P × T => (p,q.2)) (continuousAt_const.prodMk continuousAt_snd)
  exact (slice.dist (h t ht)).eventually_lt continuousAt_const (by simp [hε])

/-- The ordinary derivative of a real-parameter slice is the second
partial derivative of the joint function. -/
theorem deriv_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {q : ℝ × ℝ} (h : DifferentiableAt ℝ f q) :
    deriv (fun t => f (q.1,t)) q.2 = fderiv ℝ f q (0,1) :=
  (h.hasFDerivAt.comp (f := fun t => (q.1,t)) q.2 (hasFDerivAt_prodMk_right q.1 q.2)).hasDerivAt.deriv

theorem continuousAt_input_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {q : ℝ × ℝ} (h : ContDiffAt ℝ 1 f q) :
    ContinuousAt (fun x : ℝ × ℝ => deriv (fun t => f (x.1,t)) x.2) q := by
  have d : ContinuousAt (fun x => fderiv ℝ f x (0,1)) q :=
    (h.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  exact d.congr_of_eventuallyEq ((h.eventually (by simp)).mono fun _ hx =>
    deriv_slice (hx.differentiableAt (by simp)))

/-- Uniform first derivative convergence on the entire compact set,
including its endpoints (ordinary derivatives on open neighborhoods). -/
theorem uniform_input_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set ℝ} {f : ℝ × ℝ → E} {p : ℝ} (hK : IsCompact K)
    (h : ∀ t ∈ K, ContDiffAt ℝ 1 f (p,t)) :
    TendstoUniformlyOn (fun q => deriv (fun t => f (q,t)))
      (deriv (fun t => f (p,t))) (𝓝 p) K :=
  uniform_slice hK fun t ht => continuousAt_input_deriv (h t ht)

end SingleResidueQuartic.Lower
