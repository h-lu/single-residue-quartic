module

public import SingleResidueQuartic.PairedCounting
public import SingleResidueQuartic.AffineIsolation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Homeomorph.Lemmas

/-! The single-plane version of the common-energy count. Only `S=0` is
imposed in the chart; its uniqueness must hold among *all* nearby complex
zeros of `S`. The two-equation Bézout system is `S = 0, L = δ`. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Filter Metric MvPolynomial
open scoped Topology

/-- A holomorphic energy parameter on the local complex curve `S = 0`,
with energy as its inverse on the full curve germ. -/
structure PlaneEnergyChart (S H : PlanePolynomial) (a : ℂ) (q : Plane) where
  toFun : ℂ → Plane
  at_center : toFun a = q
  analyticAt : AnalyticAt ℂ toFun a
  eventually_mark : ∀ᶠ t in 𝓝 a, evalPlane S (toFun t) = 0 ∧ evalPlane H (toFun t) = t
  eventually_unique : ∀ᶠ w in 𝓝 q, evalPlane S w = 0 → toFun (evalPlane H w) = w

/-- The inverse of the physical coordinate map `(S,H)` constructs the
single-plane chart at any transverse mark, without any reality hypothesis. -/
theorem exists_planeEnergyChart {S H : PlanePolynomial} {a : ℂ} {q : Plane}
    (hS : evalPlane S q = 0) (ha : evalPlane H q = a)
    (hV : evalPlane (polynomialDenominator S H) q ≠ 0) :
    Nonempty (PlaneEnergyChart S H a q) := by
  obtain ⟨G, hGq, hG, hr, hl⟩ := exists_analytic_marked_coordinates
    (analyticAt_evalPlane S q) (analyticAt_evalPlane H q) (eval_polynomialDenominator S H q ▸ hV)
  rw [hS, ha] at hGq hG hr
  have hs : AnalyticAt ℂ (fun t : ℂ => ((0 : ℂ), t)) a := analyticAt_const.prod analyticAt_id
  refine ⟨⟨fun t => G (0, t), hGq, hG.comp hs, ?_, ?_⟩⟩
  · filter_upwards [hs.continuousAt.tendsto.eventually hr] with t ht
    exact ⟨congrArg Prod.fst ht, congrArg Prod.snd ht⟩
  · filter_upwards [hl] with w hw hs
    simpa only [hs] using hw

/-- The chart extends the actual marking near a real energy. In particular
it is not an independently chosen branch of the algebraic curve. -/
theorem exists_real_planeEnergyChart {S H : PlanePolynomial} {a : ℝ} {z : ℝ → Plane}
    (hz : ContinuousAt z a)
    (hmark : ∀ᶠ t : ℝ in 𝓝 a, evalPlane S (z t) = 0 ∧ evalPlane H (z t) = (t : ℂ))
    (hV : evalPlane (polynomialDenominator S H) (z a) ≠ 0) :
    ∃ G : PlaneEnergyChart S H (a : ℂ) (z a), ∀ᶠ t : ℝ in 𝓝 a, G.toFun t = z t := by
  obtain ⟨G⟩ := exists_planeEnergyChart hmark.self_of_nhds.1 hmark.self_of_nhds.2 hV
  refine ⟨G, ?_⟩
  filter_upwards [hmark, hz.eventually G.eventually_unique] with t ht huniq
  simpa only [ht.2] using huniq ht.1

/-- The same parametrization defines a chart at every sufficiently nearby
complex energy. -/
theorem PlaneEnergyChart.eventually_recenter {S H : PlanePolynomial} {a : ℂ} {q : Plane}
    (G : PlaneEnergyChart S H a q) : ∀ᶠ t in 𝓝 a,
    ∃ G' : PlaneEnergyChart S H t (G.toFun t), G'.toFun = G.toFun := by
  have huniq : ∀ᶠ w in 𝓝 (G.toFun a), ∀ᶠ w' in 𝓝 w,
      evalPlane S w' = 0 → G.toFun (evalPlane H w') = w' := by
    simpa only [G.at_center] using G.eventually_unique.eventually_nhds
  filter_upwards [G.analyticAt.eventually_analyticAt, G.eventually_mark.eventually_nhds,
    G.analyticAt.continuousAt.eventually huniq] with t hat hmark hu
  exact ⟨⟨G.toFun, rfl, hat, hmark, hu⟩, rfl⟩

/-- Every finite-order level cut is Euclidean-isolated among all nearby
solutions of the two equations, even if there are other curve components.
In particular this also applies to the unshifted multiple zero. -/
theorem PlaneEnergyChart.eventually_eq_of_level {S H : PlanePolynomial} {a : ℂ} {q : Plane}
    (G : PlaneEnergyChart S H a q) (L : PlanePolynomial)
    (hord : analyticOrderAt (fun t => evalPlane L (G.toFun t) - evalPlane L q) a ≠ ⊤) :
    ∀ᶠ w in 𝓝 q, evalPlane S w = 0 → evalPlane L w = evalPlane L q → w = q := by
  have hF := ((analyticAt_evalPlane L _).comp G.analyticAt).fun_sub (analyticAt_const (v := evalPlane L q))
  have hE : evalPlane H q = a := by
    simpa only [G.at_center] using G.eventually_mark.self_of_nhds.2
  have hnear : ∀ᶠ t in 𝓝 (evalPlane H q), t ≠ a → evalPlane L (G.toFun t) - evalPlane L q ≠ 0 := by
    rw [hE]
    have hp := hF.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h => hord (analyticOrderAt_eq_top.2 h))
    simpa only [eventually_nhdsWithin_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Function.comp_apply] using hp
  filter_upwards [G.eventually_unique, (analyticAt_evalPlane H q).continuousAt.eventually hnear]
    with w huniq hf hm hw
  have he : evalPlane H w = a := by
    by_contra hne
    exact hf hne (by rw [huniq hm, hw, sub_self])
  rw [← huniq hm, he, G.at_center]

/-- A central level zero of finite order `m` gives exactly `m` different
chart roots after each sufficiently small nonzero complex shift. All of the
corresponding plane points are isolated for the actual two polynomial equations.
The closed energy disk may be chosen inside any prescribed neighborhood. -/
theorem PlaneEnergyChart.exists_isolated_shifted_points {S H : PlanePolynomial} {a : ℂ} {q : Plane}
    (G : PlaneEnergyChart S H a q) (L : PlanePolynomial) {W : Set ℂ}
    (h0 : evalPlane L q = 0) (hord : analyticOrderAt (evalPlane L ∘ G.toFun) a ≠ ⊤) (hW : W ∈ 𝓝 a) :
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ closedBall a r ⊆ W ∧
      ∀ δ : ℂ, δ ≠ 0 → ‖δ‖ < η → ∃ T : Finset Plane,
        T.card = analyticOrderNatAt (evalPlane L ∘ G.toFun) a ∧
        (∀ w, w ∈ T ↔ ∃ t ∈ ball a r, evalPlane L (G.toFun t) = δ ∧ G.toFun t = w) ∧
        ∀ w ∈ T, evalPlane H w ∈ ball a r ∧ evalPlane S w = 0 ∧ evalPlane L w = δ ∧
          ∀ᶠ v in 𝓝 w, evalPlane S v = 0 → evalPlane L v = δ → v = w := by
  classical
  let f := evalPlane L ∘ G.toFun
  have hf : AnalyticAt ℂ f a := (analyticAt_evalPlane L _).comp G.analyticAt
  have hfa : f a = 0 := by simpa only [f, Function.comp_apply, G.at_center] using h0
  let E := {t : ℂ | t ∈ W ∧ ∃ G' : PlaneEnergyChart S H t (G.toFun t), G'.toFun = G.toFun}
  have hE : E ∈ 𝓝 a := (show ∀ᶠ t in 𝓝 a, t ∈ W from hW).and G.eventually_recenter
  obtain ⟨r, η, hr, hη, hsub, hshift⟩ := exists_distinct_zeros_of_small_shift hf hfa hord hE
  refine ⟨r, η, hr, hη, fun t ht => (hsub ht).1, ?_⟩
  intro δ hδ hδsmall
  obtain ⟨Z, hZ, hderiv, hcard⟩ := hshift δ hδ hδsmall
  have hchart (t : ℂ) (ht : t ∈ Z) : ∃ G' : PlaneEnergyChart S H t (G.toFun t), G'.toFun = G.toFun :=
    (hsub (ball_subset_closedBall ((hZ t).mp ht).1)).2
  have hmark (t : ℂ) (ht : t ∈ Z) : evalPlane S (G.toFun t) = 0 ∧ evalPlane H (G.toFun t) = t := by
    obtain ⟨G', hG'⟩ := hchart t ht
    simpa only [hG'] using G'.eventually_mark.self_of_nhds
  refine ⟨Z.image G.toFun, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, hcard]
    intro s hs t ht heq
    rw [← (hmark s hs).2, ← (hmark t ht).2, heq]
  · intro w
    simp only [Finset.mem_image, hZ, f, Function.comp_apply, and_assoc]
  · intro w hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    have hmem := (hZ t).mp ht
    have hshift_eq : evalPlane L (G.toFun t) = δ := hmem.2
    refine ⟨by simpa only [(hmark t ht).2] using hmem.1, (hmark t ht).1, hshift_eq, ?_⟩
    obtain ⟨G', hG'⟩ := hchart t ht
    have hsimple := ((analyticAt_evalPlane L _).comp G'.analyticAt).analyticOrderAt_sub_eq_one_of_deriv_ne_zero
      (by simpa only [hG'] using hderiv t ht)
    have heq : analyticOrderAt (fun s => evalPlane L (G'.toFun s) - evalPlane L (G.toFun t)) t = 1 := by
      simpa only [Function.comp_apply, G'.at_center] using hsimple
    have hiso := G'.eventually_eq_of_level L (by rw [heq]; exact ENat.natCast_ne_top 1)
    simpa only [hshift_eq] using hiso

/-- A common nonzero complex shift realizes the summed orders at a finite
collection of distinct energies. Disjoint energy disks prevent overlap even
if different charts belong to the same complex curve component. -/
theorem exists_common_shift_isolated_plane_points {ι : Type*} [Fintype ι] {S H : PlanePolynomial}
    {a : ι → ℂ} {q : ι → Plane} (ha : Function.Injective a)
    (G : ∀ i, PlaneEnergyChart S H (a i) (q i)) (L : PlanePolynomial)
    (hzero : ∀ i, evalPlane L (q i) = 0)
    (hord : ∀ i, analyticOrderAt (evalPlane L ∘ (G i).toFun) (a i) ≠ ⊤) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℂ, δ ≠ 0 → ‖δ‖ < ε → ∃ T : Finset Plane,
      T.card = ∑ i, analyticOrderNatAt (evalPlane L ∘ (G i).toFun) (a i) ∧
      ∀ w ∈ T, evalPlane S w = 0 ∧ evalPlane L w = δ ∧
        ∀ᶠ v in 𝓝 w, evalPlane S v = 0 → evalPlane L v = δ → v = w := by
  classical
  obtain ⟨W, hW, hdisj⟩ := (Set.finite_range a).t2_separation
  choose r η hr hη hsub hshift using fun i =>
    (G i).exists_isolated_shifted_points L (hzero i) (hord i) ((hW (a i)).2.mem_nhds (hW (a i)).1)
  have hsmall : ∀ᶠ δ : ℂ in 𝓝 0, ∀ i, ‖δ‖ < η i := by
    refine eventually_all.2 (fun i => ?_)
    exact (continuous_norm.continuousAt (x := (0 : ℂ))).eventually_lt continuousAt_const (by simpa using hη i)
  obtain ⟨ε, hε, hεsmall⟩ := eventually_nhds_iff_ball.mp hsmall
  refine ⟨ε, hε, ?_⟩
  intro δ hδ hδsmall
  have hδball : δ ∈ ball (0 : ℂ) ε := by simpa only [mem_ball, dist_zero_right] using hδsmall
  choose T hTcard hTroot hT using fun i => hshift i δ hδ (hεsmall δ hδball i)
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

/-- The physical two coordinates in the affine space used by PaperLib. -/
def planeAffineCoordinates : Plane ≃ₜ (Fin 2 → ℂ) := Homeomorph.finTwoArrow.symm

theorem planeAffineCoordinates_eq (w : Plane) : planeAffineCoordinates w = planeCoordinates w := by
  funext i
  fin_cases i <;> rfl

/-- Just two equations in the physical plane, not the paired system restricted
by extra equations. -/
def planeShiftSystem (S L : PlanePolynomial) (δ : ℂ) : Fin 2 → PlanePolynomial :=
  ![S, L - C δ]

theorem planeShiftSystem_zero_iff (S L : PlanePolynomial) (δ : ℂ) (w : Plane) :
    (∀ i, eval (planeAffineCoordinates w) (planeShiftSystem S L δ i) = 0) ↔
      evalPlane S w = 0 ∧ evalPlane L w = δ := by
  simp [planeAffineCoordinates_eq, planeShiftSystem, Fin.forall_fin_succ, evalPlane, sub_eq_zero]

/-- Subtracting the common constant does not raise the degree cap on the level. -/
theorem planeShiftSystem_totalDegree_le (S : PlanePolynomial) {L : PlanePolynomial}
    (δ : ℂ) {m : ℕ} (hL : L.totalDegree ≤ m) (i : Fin 2) :
    (planeShiftSystem S L δ i).totalDegree ≤ (![S.totalDegree, m] : Fin 2 → ℕ) i := by
  fin_cases i
  · exact le_rfl
  · exact (totalDegree_sub_C_le L δ).trans hL

/-- Transport Euclidean isolation to the same two polynomial equations on
affine coordinate functions. -/
theorem planeShiftSystem_euclidean {S L : PlanePolynomial} {δ : ℂ} {w : Plane}
    (hS : evalPlane S w = 0) (hL : evalPlane L w = δ)
    (hiso : ∀ᶠ v in 𝓝 w, evalPlane S v = 0 → evalPlane L v = δ → v = w) :
    (∀ i, eval (planeAffineCoordinates w) (planeShiftSystem S L δ i) = 0) ∧
      ∀ᶠ x in 𝓝 (planeAffineCoordinates w),
        (∀ i, eval x (planeShiftSystem S L δ i) = 0) → x = planeAffineCoordinates w := by
  refine ⟨(planeShiftSystem_zero_iff S L δ w).2 ⟨hS, hL⟩, ?_⟩
  have hnear : ∀ᶠ x in 𝓝 (planeAffineCoordinates w),
      evalPlane S (planeAffineCoordinates.symm x) = 0 →
        evalPlane L (planeAffineCoordinates.symm x) = δ → planeAffineCoordinates.symm x = w :=
    (planeAffineCoordinates.continuous_symm.continuousAt (x := planeAffineCoordinates w)).eventually
      (by simpa only [Homeomorph.symm_apply_apply] using hiso)
  filter_upwards [hnear] with x hx hzero
  have hmark := (planeShiftSystem_zero_iff S L δ (planeAffineCoordinates.symm x)).1
    (by simpa only [Homeomorph.apply_symm_apply] using hzero)
  simpa only [Homeomorph.apply_symm_apply] using congrArg planeAffineCoordinates (hx hmark.1 hmark.2)

/-- The isolated point ideal satisfies the exact minimal-prime hypothesis
of the pinned affine Bézout theorem. -/
theorem planeShift_isIsolatedZero {S L : PlanePolynomial} {δ : ℂ} {w : Plane}
    (hS : evalPlane S w = 0) (hL : evalPlane L w = δ)
    (hiso : ∀ᶠ v in 𝓝 w, evalPlane S v = 0 → evalPlane L v = δ → v = w) :
    PaperLib.AlgebraicGeometry.AffineSpace.IsIsolatedZero ℂ (planeShiftSystem S L δ)
      (planeAffineCoordinates w) :=
  AffineIsolation.isIsolatedZero_of_euclidean
    (planeShiftSystem_euclidean hS hL hiso).1 (planeShiftSystem_euclidean hS hL hiso).2

/-- Affine Bézout with degree caps `(deg S,m)`, allowing arbitrary
positive-dimensional components elsewhere in the zero locus. -/
theorem planeShift_card_le {S L : PlanePolynomial} {δ : ℂ} {m : ℕ} (hL : L.totalDegree ≤ m)
    (T : Finset Plane)
    (hT : ∀ w ∈ T, evalPlane S w = 0 ∧ evalPlane L w = δ ∧
      ∀ᶠ v in 𝓝 w, evalPlane S v = 0 → evalPlane L v = δ → v = w) :
    T.card ≤ S.totalDegree * m := by
  let T' := T.map planeAffineCoordinates.toEquiv.toEmbedding
  have hbound := AffineIsolation.card_le_prod_totalDegree_of_euclidean
    (planeShiftSystem S L δ) ![S.totalDegree, m] (planeShiftSystem_totalDegree_le S δ hL) T' (by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨hmark, hlevel, hiso⟩ := hT w hw
      exact planeShiftSystem_euclidean hmark hlevel hiso)
  simpa [T', Fin.prod_univ_two] using hbound

/-- The sum of complex level orders on single-plane transverse charts at
distinct energies is bounded by the two degree caps. -/
theorem sum_plane_order_le_degree_product {ι : Type*} [Fintype ι]
    {S H : PlanePolynomial} {a : ι → ℂ} {q : ι → Plane} (ha : Function.Injective a)
    (G : ∀ i, PlaneEnergyChart S H (a i) (q i)) (L : PlanePolynomial) {m : ℕ}
    (hL : L.totalDegree ≤ m) (hzero : ∀ i, evalPlane L (q i) = 0)
    (hord : ∀ i, analyticOrderAt (evalPlane L ∘ (G i).toFun) (a i) ≠ ⊤) :
    (∑ i, analyticOrderNatAt (evalPlane L ∘ (G i).toFun) (a i)) ≤ S.totalDegree * m := by
  obtain ⟨ε, hε, hshift⟩ := exists_common_shift_isolated_plane_points ha G L hzero hord
  let δ : ℂ := (ε / 2 : ℝ)
  have hδ : δ ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hε).ne'
  have hδsmall : ‖δ‖ < ε := by
    simpa only [δ, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le] using half_lt_self hε
  obtain ⟨T, hcard, hT⟩ := hshift δ hδ hδsmall
  simpa only [hcard] using planeShift_card_le hL T hT

end SingleResidueQuartic
