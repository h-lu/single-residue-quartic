module

public import SingleResidueQuartic.PairedOrder
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche

/-! The local Rouché step toward affine Bézout. After a common small shift
of the level, each zero of finite order gives that many distinct,
Euclidean-isolated solutions. Algebraic minimal-prime isolation and the
global degree-product bound are separate. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Filter Metric
open scoped Topology

private theorem eventually_ne_zero_of_order_ne_top {f : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (hord : analyticOrderAt f a ≠ ⊤) :
    ∀ᶠ t in 𝓝 a, t ≠ a → f t ≠ 0 := by
  have hp := hf.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun h => hord (analyticOrderAt_eq_top.2 h))
  simpa only [eventually_nhdsWithin_iff, Set.mem_compl_iff, Set.mem_singleton_iff] using hp

/-- On a sufficiently small disk, any sufficiently small nonzero level shift
splits the entire central order into distinct simple roots. The disk can be
chosen inside any prescribed neighborhood, and contains no critical point
other than possibly its center. -/
theorem exists_distinct_zeros_of_small_shift {f : ℂ → ℂ} {a : ℂ} {W : Set ℂ}
    (hf : AnalyticAt ℂ f a) (h0 : f a = 0) (hord : analyticOrderAt f a ≠ ⊤) (hW : W ∈ 𝓝 a) :
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ closedBall a r ⊆ W ∧
      ∀ δ : ℂ, δ ≠ 0 → ‖δ‖ < η → ∃ Z : Finset ℂ,
        (∀ t, t ∈ Z ↔ t ∈ ball a r ∧ f t = δ) ∧
        (∀ t ∈ Z, deriv f t ≠ 0) ∧ Z.card = analyticOrderNatAt f a := by
  classical
  have hdord : analyticOrderAt (deriv f) a ≠ ⊤ :=
    mt (analyticOrderAt_deriv_eq_top_iff_of_eq_zero hf h0).mp hord
  have hnear : ∀ᶠ t in 𝓝 a, AnalyticAt ℂ f t ∧ (t ≠ a → f t ≠ 0) ∧
      (t ≠ a → deriv f t ≠ 0) ∧ t ∈ W :=
    hf.eventually_analyticAt.and ((eventually_ne_zero_of_order_ne_top hf hord).and
      ((eventually_ne_zero_of_order_ne_top hf.deriv hdord).and hW))
  obtain ⟨ε, hε, hnear⟩ := eventually_nhds_iff_ball.mp hnear
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hball : closedBall a r ⊆ ball a ε := closedBall_subset_ball (half_lt_self hε)
  have hf_cl : AnalyticOnNhd ℂ f (closedBall a r) := fun t ht => (hnear t (hball ht)).1
  have hb0 (t : ℂ) (ht : t ∈ sphere a r) : f t ≠ 0 := by
    apply (hnear t (hball (sphere_subset_closedBall ht))).2.1
    rintro rfl
    rw [mem_sphere, dist_self] at ht
    exact hr.ne' ht.symm
  obtain ⟨b, hb, hmin⟩ := (isCompact_sphere a r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) (hf_cl.continuousOn.mono sphere_subset_closedBall).norm
  have hη : 0 < ‖f b‖ := norm_pos_iff.mpr (hb0 b hb)
  have hcount : (∑ᶠ t ∈ ball a r, analyticOrderNatAt f t) = analyticOrderNatAt f a := by
    obtain ⟨Z, hZ, hsum⟩ :=
      hf_cl.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum (sphere_subset_closedBall hb) (hb0 b hb)
    have hZ' : Z = {a} := by
      ext t
      rw [hZ, Finset.mem_singleton]
      constructor
      · intro ht
        by_contra hne
        exact (hnear t (hball (ball_subset_closedBall ht.1))).2.1 hne ht.2
      · rintro rfl
        exact ⟨mem_ball_self hr, h0⟩
    simpa only [hZ', Finset.sum_singleton] using hsum
  refine ⟨r, ‖f b‖, hr, hη, fun t ht => (hnear t (hball ht)).2.2.2, ?_⟩
  intro δ hδ hδη
  let g : ℂ → ℂ := fun t => f t - δ
  have hsmall (t : ℂ) (ht : t ∈ sphere a r) : ‖δ‖ < ‖f t‖ := hδη.trans_le (hmin ht)
  have hg : AnalyticOnNhd ℂ g (closedBall a r) := hf_cl.fun_sub analyticOnNhd_const
  have hg_b : g b ≠ 0 := by
    intro heq
    have h := hsmall b hb
    rw [sub_eq_zero.mp heq] at h
    exact lt_irrefl _ h
  have hrouche := TauCeti.rouche hf_cl hg (fun t ht => by simpa only [g, sub_sub_cancel] using hsmall t ht)
  obtain ⟨Z, hZ, hsum⟩ :=
    hg.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum (sphere_subset_closedBall hb) hg_b
  have hZ' (t : ℂ) : t ∈ Z ↔ t ∈ ball a r ∧ f t = δ := by rw [hZ, show g t = 0 ↔ _ from sub_eq_zero]
  have hderiv (t : ℂ) (ht : t ∈ Z) : deriv f t ≠ 0 := by
    obtain ⟨ht, htδ⟩ := (hZ' t).mp ht
    apply (hnear t (hball (ball_subset_closedBall ht))).2.2.1
    rintro rfl
    exact hδ (htδ.symm.trans h0)
  have hsimple (t : ℂ) (ht : t ∈ Z) : analyticOrderNatAt g t = 1 := by
    have htg := (hZ t).mp ht
    have horder := (hg t (ball_subset_closedBall htg.1)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      htg.2 (by simpa only [g, deriv_sub_const] using hderiv t ht)
    simp [analyticOrderNatAt, horder]
  refine ⟨Z, hZ', hderiv, ?_⟩
  calc
    Z.card = ∑ t ∈ Z, analyticOrderNatAt g t := by rw [Finset.sum_congr rfl hsimple]; simp
    _ = ∑ᶠ t ∈ ball a r, analyticOrderNatAt g t := hsum.symm
    _ = ∑ᶠ t ∈ ball a r, analyticOrderNatAt f t := hrouche.symm
    _ = analyticOrderNatAt f a := hcount

/-- The same chart works as a germ at each sufficiently nearby energy. -/
theorem PairedEnergyChart.eventually_recenter {S H : PlanePolynomial} {a : ℂ} {q : PairedPlane}
    (G : PairedEnergyChart S H a q) : ∀ᶠ t in 𝓝 a,
    ∃ G' : PairedEnergyChart S H t (G.toFun t), G'.toFun = G.toFun := by
  have huniq : ∀ᶠ w in 𝓝 (G.toFun a), ∀ᶠ w' in 𝓝 w,
      IsPairedMark S H w' → G.toFun (evalPlane H w'.1) = w' := by
    simpa only [G.at_center] using G.eventually_unique.eventually_nhds
  filter_upwards [G.analyticAt.eventually_analyticAt, G.eventually_mark.eventually_nhds,
    G.analyticAt.continuousAt.eventually huniq] with t hat hmark hu
  exact ⟨⟨G.toFun, rfl, hat, hmark, hu⟩, rfl⟩

/-- A finite-order cut of the chart is isolated among all points satisfying
the three marking equations in a Euclidean neighborhood of its center. -/
theorem PairedEnergyChart.eventually_eq_of_level {S H : PlanePolynomial} {a : ℂ} {q : PairedPlane}
    (G : PairedEnergyChart S H a q) (L : PairedPolynomial)
    (hord : analyticOrderAt (fun t => evalPaired L (G.toFun t) - evalPaired L q) a ≠ ⊤) :
    ∀ᶠ w in 𝓝 q, IsPairedMark S H w → evalPaired L w = evalPaired L q → w = q := by
  have hF := ((analyticAt_evalPaired L _).comp G.analyticAt).fun_sub (analyticAt_const (v := evalPaired L q))
  have hE : evalPlane H q.1 = a := by
    simpa only [G.at_center] using G.eventually_mark.self_of_nhds.2
  have hcont : ContinuousAt (fun w : PairedPlane => evalPlane H w.1) q :=
    (analyticAt_evalPlane H q.1).continuousAt.comp continuous_fst.continuousAt
  have hnear : ∀ᶠ t in 𝓝 (evalPlane H q.1), t ≠ a → evalPaired L (G.toFun t) - evalPaired L q ≠ 0 := by
    rw [hE]
    exact eventually_ne_zero_of_order_ne_top hF hord
  filter_upwards [G.eventually_unique, hcont.eventually hnear] with w huniq hf hm hw
  have he : evalPlane H w.1 = a := by
    by_contra hne
    exact hf hne (by rw [huniq hm, hw, sub_self])
  rw [← huniq hm, he, G.at_center]

/-- A central level zero of order `m` supplies `m` different Euclidean-isolated
solutions to the shifted four equations. The disk can be placed in a
prescribed neighborhood so disks from distinct energies can be kept disjoint. -/
theorem PairedEnergyChart.exists_isolated_shifted_pairs {S H : PlanePolynomial} {a : ℂ} {q : PairedPlane}
    (G : PairedEnergyChart S H a q) (L : PairedPolynomial) {W : Set ℂ}
    (h0 : evalPaired L q = 0) (hord : analyticOrderAt (evalPaired L ∘ G.toFun) a ≠ ⊤) (hW : W ∈ 𝓝 a) :
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ closedBall a r ⊆ W ∧
      ∀ δ : ℂ, δ ≠ 0 → ‖δ‖ < η → ∃ T : Finset PairedPlane,
        T.card = analyticOrderNatAt (evalPaired L ∘ G.toFun) a ∧
        ∀ w ∈ T, evalPlane H w.1 ∈ ball a r ∧ IsPairedMark S H w ∧ evalPaired L w = δ ∧
          ∀ᶠ v in 𝓝 w, IsPairedMark S H v → evalPaired L v = δ → v = w := by
  classical
  let f := evalPaired L ∘ G.toFun
  have hf : AnalyticAt ℂ f a := (analyticAt_evalPaired L _).comp G.analyticAt
  have hfa : f a = 0 := by simpa only [f, Function.comp_apply, G.at_center] using h0
  let E := {t : ℂ | t ∈ W ∧ ∃ G' : PairedEnergyChart S H t (G.toFun t), G'.toFun = G.toFun}
  have hE : E ∈ 𝓝 a := (show ∀ᶠ t in 𝓝 a, t ∈ W from hW).and G.eventually_recenter
  obtain ⟨r, η, hr, hη, hsub, hshift⟩ := exists_distinct_zeros_of_small_shift hf hfa hord hE
  refine ⟨r, η, hr, hη, fun t ht => (hsub ht).1, ?_⟩
  intro δ hδ hδsmall
  obtain ⟨Z, hZ, hderiv, hcard⟩ := hshift δ hδ hδsmall
  have hchart (t : ℂ) (ht : t ∈ Z) : ∃ G' : PairedEnergyChart S H t (G.toFun t), G'.toFun = G.toFun :=
    (hsub (ball_subset_closedBall ((hZ t).mp ht).1)).2
  have hmark (t : ℂ) (ht : t ∈ Z) : IsPairedMark S H (G.toFun t) ∧ evalPlane H (G.toFun t).1 = t := by
    obtain ⟨G', hG'⟩ := hchart t ht
    simpa only [hG'] using G'.eventually_mark.self_of_nhds
  refine ⟨Z.image G.toFun, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, hcard]
    intro s hs t ht heq
    rw [← (hmark s hs).2, ← (hmark t ht).2, heq]
  · intro w hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    have hmem := (hZ t).mp ht
    have hshift_eq : evalPaired L (G.toFun t) = δ := hmem.2
    refine ⟨by simpa only [(hmark t ht).2] using hmem.1, (hmark t ht).1, hshift_eq, ?_⟩
    obtain ⟨G', hG'⟩ := hchart t ht
    have hsimple := ((analyticAt_evalPaired L _).comp G'.analyticAt).analyticOrderAt_sub_eq_one_of_deriv_ne_zero
      (by simpa only [hG'] using hderiv t ht)
    have heq : analyticOrderAt (fun s => evalPaired L (G'.toFun s) - evalPaired L (G.toFun t)) t = 1 := by
      simpa only [Function.comp_apply, G'.at_center] using hsimple
    have hiso := G'.eventually_eq_of_level L (by rw [heq]; exact ENat.natCast_ne_top 1)
    simpa only [hshift_eq] using hiso

/-- One nonzero shift works for a finite collection of distinct centered
energies. Their contribution to the count adds because the energy disks are
disjoint. The isolated points here are in the Euclidean sense. -/
theorem exists_common_shift_isolated_pairs {ι : Type*} [Fintype ι] {S H : PlanePolynomial}
    {a : ι → ℂ} {q : ι → PairedPlane} (ha : Function.Injective a)
    (G : ∀ i, PairedEnergyChart S H (a i) (q i)) (L : PairedPolynomial)
    (hzero : ∀ i, evalPaired L (q i) = 0)
    (hord : ∀ i, analyticOrderAt (evalPaired L ∘ (G i).toFun) (a i) ≠ ⊤) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℂ, δ ≠ 0 → ‖δ‖ < ε → ∃ T : Finset PairedPlane,
      T.card = ∑ i, analyticOrderNatAt (evalPaired L ∘ (G i).toFun) (a i) ∧
      ∀ w ∈ T, IsPairedMark S H w ∧ evalPaired L w = δ ∧
        ∀ᶠ v in 𝓝 w, IsPairedMark S H v → evalPaired L v = δ → v = w := by
  classical
  obtain ⟨W, hW, hdisj⟩ := (Set.finite_range a).t2_separation
  choose r η hr hη hsub hshift using fun i =>
    (G i).exists_isolated_shifted_pairs L (hzero i) (hord i) ((hW (a i)).2.mem_nhds (hW (a i)).1)
  have hsmall : ∀ᶠ δ : ℂ in 𝓝 0, ∀ i, ‖δ‖ < η i := by
    refine eventually_all.2 (fun i => ?_)
    exact (continuous_norm.continuousAt (x := (0 : ℂ))).eventually_lt continuousAt_const (by simpa using hη i)
  obtain ⟨ε, hε, hεsmall⟩ := eventually_nhds_iff_ball.mp hsmall
  refine ⟨ε, hε, ?_⟩
  intro δ hδ hδsmall
  have hδball : δ ∈ ball (0 : ℂ) ε := by simpa only [mem_ball, dist_zero_right] using hδsmall
  choose T hTcard hT using fun i => hshift i δ hδ (hεsmall δ hδball i)
  have hTdisj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint T := by
    intro i _ j _ hij
    refine Finset.disjoint_left.2 (fun w hwi hwj => ?_)
    have hi := hsub i (ball_subset_closedBall (hT i w hwi).1)
    have hj := hsub j (ball_subset_closedBall (hT j w hwj).1)
    exact Set.disjoint_left.1 (hdisj (Set.mem_range_self i) (Set.mem_range_self j) (ha.ne hij)) hi hj
  refine ⟨Finset.univ.biUnion T, ?_, ?_⟩
  · rw [Finset.card_biUnion hTdisj]
    simp only [hTcard]
  · intro w hw
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hw
    exact (hT i w hi).2

end SingleResidueQuartic
