module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Calculus.LocalExtr.Rolle

/-! Real zero stability for a jointly analytic family on a compact set of energies.
At a zero of order `m` it is the `m`-th energy derivative, not necessarily the
first, that stays nonzero. Iterated Rolle counts distinct perturbed zeros. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Filter Set
open scoped Topology

/-- The sum of the real analytic zero orders on the set of energies under study.
The count theorems below establish finiteness before using this sum. -/
def zeroOrderCount (M : ℝ → ℝ) (K : Set ℝ) : ℕ :=
  ∑ᶠ h ∈ {h ∈ K | M h = 0}, analyticOrderNatAt M h

/-- A finite selection of distinct zeros, even at the endpoints, has at most
`m` members if the `m`-th derivative never vanishes on the interval. -/
theorem card_le_of_iteratedDeriv_ne_zero {f : ℝ → ℝ} {W : Set ℝ} (hW : W.OrdConnected)
    {m : ℕ} (hc : ∀ j < m, ContinuousOn (iteratedDeriv j f) W)
    (hm : ∀ x ∈ W, iteratedDeriv m f x ≠ 0) (s : Finset ℝ)
    (hs : ∀ x ∈ s, x ∈ W ∧ f x = 0) : s.card ≤ m := by
  induction m generalizing f s with
  | zero =>
    have h : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      hm x (hs x hx).1 (by simpa only [iteratedDeriv_zero] using (hs x hx).2)
    simp [h]
  | succ m ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    have hsub : Icc (s.min' hne) (s.max' hne) ⊆ W :=
      hW.out (hs _ (s.min'_mem hne)).1 (hs _ (s.max'_mem hne)).1
    have hcont : ContinuousOn f W := by simpa only [iteratedDeriv_zero] using hc 0 m.zero_lt_succ
    obtain ⟨t, htcard, htzero, htbetween, _⟩ :=
      TauCeti.exists_finset_deriv_eq_zero hne (hcont.mono hsub) (fun x hx => (hs x hx).2)
    have ht : ∀ x ∈ t, x ∈ W ∧ deriv f x = 0 := by
      intro x hx
      obtain ⟨a, ha, b, hb, hax, hxb⟩ := htbetween x hx
      exact ⟨hW.out (hs a ha).1 (hs b hb).1 ⟨hax.le, hxb.le⟩, htzero x hx⟩
    have hb := ih (f := deriv f) (s := t)
      (fun j hj => by simpa only [← iteratedDeriv_succ'] using hc (j + 1) (Nat.succ_lt_succ hj))
      (by simpa only [← iteratedDeriv_succ'] using hm) ht
    rw [← htcard]
    exact Nat.succ_le_succ hb

/-- The derivative test also excludes infinitely many zeros. Extended
cardinality is used so an infinite zero set cannot count as zero. -/
theorem encard_zeros_le_of_iteratedDeriv_ne_zero {f : ℝ → ℝ} {W : Set ℝ} (hW : W.OrdConnected)
    {m : ℕ} (hc : ∀ j < m, ContinuousOn (iteratedDeriv j f) W)
    (hm : ∀ x ∈ W, iteratedDeriv m f x ≠ 0) : {x ∈ W | f x = 0}.encard ≤ m := by
  let Z := {x ∈ W | f x = 0}
  have hbound (s : Finset ℝ) (hs : (s : Set ℝ) ⊆ Z) : s.card ≤ m :=
    card_le_of_iteratedDeriv_ne_zero hW hc hm s (fun x hx => hs hx)
  rcases Z.finite_or_infinite with hZ | hZ
  · rw [hZ.encard_eq_coe_toFinset_card, Nat.cast_le]
    exact hbound hZ.toFinset (by simp)
  · obtain ⟨s, hs, hs'⟩ := hZ.exists_subset_card_eq (m + 1)
    exact (Nat.not_succ_le_self _ (hs' ▸ hbound s hs)).elim

/-- The energy direction in `(ε,h)` coordinates. -/
private def energyDeriv (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ F p (0, 1)

private def energyJet : ℕ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ
  | 0, F => F
  | n + 1, F => energyDeriv (energyJet n F)

private theorem analyticAt_energyJet {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : AnalyticAt ℝ F p) (n : ℕ) : AnalyticAt ℝ (energyJet n F) p := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    exact ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).analyticAt _).comp ih.fderiv

private theorem energyJet_eq_iteratedDeriv {F : ℝ × ℝ → ℝ} {e x : ℝ}
    (hF : AnalyticAt ℝ F (e, x)) (n : ℕ) :
    energyJet n F (e, x) = iteratedDeriv n (fun y => F (e, y)) x := by
  induction n generalizing x with
  | zero => simp [energyJet]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hslice : ∀ᶠ y in 𝓝 x, AnalyticAt ℝ F (e, y) :=
      (continuousAt_const.prodMk continuousAt_id).eventually hF.eventually_analyticAt
    have heq : (fun y => energyJet n F (e, y)) =ᶠ[𝓝 x]
        iteratedDeriv n (fun y => F (e, y)) :=
      hslice.mono fun y hy => ih hy
    rw [← heq.deriv_eq]
    exact (((analyticAt_energyJet hF n).differentiableAt.hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right e x)).hasDerivAt.deriv).symm

/-- A jointly analytic normalized displacement has at most the total real
zero order of its base slice, eventually in the parameter. The compact set
need not be open or connected. In particular `K` can be the full `Icc a b`. -/
theorem eventually_encard_zeros_le_zeroOrderCount {F : ℝ × ℝ → ℝ} {M : ℝ → ℝ}
    {K J : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J) (hJ : IsOpen J)
    (hJconn : IsPreconnected J) (hM : AnalyticOnNhd ℝ M J) (hMne : ∃ h ∈ J, M h ≠ 0)
    (hF : ∀ h ∈ K, AnalyticAt ℝ F (0, h)) (hbase : EqOn (fun h => F (0, h)) M J) :
    ∀ᶠ e : ℝ in 𝓝 0, {h ∈ K | F (e, h) = 0}.encard ≤ (zeroOrderCount M K : ℕ∞) := by
  classical
  obtain ⟨b, hb, hbne⟩ := hMne
  let Z := {h ∈ K | M h = 0}
  have hZ : Z.Finite := hM.finite_setOf_mem_and_eq_zero_of_isCompact hJconn hb hbne hK hKJ
  let s := hZ.toFinset
  let m := fun h : ℝ => analyticOrderNatAt M h
  have hwindow (z : s) : ∃ W : Set ℝ, IsOpen W ∧ z.val ∈ W ∧
      ∀ᶠ e : ℝ in 𝓝 0, {h ∈ W | F (e, h) = 0}.encard ≤ (m z : ℕ∞) := by
    have hz : (z : ℝ) ∈ Z := hZ.mem_toFinset.mp z.property
    have hzJ := hKJ hz.1
    have hFz := hF z hz.1
    have hord : analyticOrderAt M z ≠ ⊤ :=
      hM.analyticOrderAt_ne_top_of_isPreconnected hJconn hb hzJ
        (((hM b hb).analyticOrderAt_eq_zero.mpr hbne).trans_ne (by simp))
    have hm : iteratedDeriv (m z) M z ≠ 0 :=
      ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hM z hzJ)).mp
        (Nat.cast_analyticOrderNatAt hord).symm).2
    have hbder := EventuallyEq.iteratedDeriv_eq (m z) (hbase.eventuallyEq_of_mem (hJ.mem_nhds hzJ))
    have hjet : energyJet (m z) F (0, z) ≠ 0 := by
      rw [energyJet_eq_iteratedDeriv hFz, hbder]
      exact hm
    have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, (z : ℝ)),
        AnalyticAt ℝ F p ∧ energyJet (m z) F p ≠ 0 :=
      hFz.eventually_analyticAt.and ((analyticAt_energyJet hFz _).continuousAt.eventually_ne hjet)
    obtain ⟨U, hU, V, hV, huv⟩ := mem_nhds_prod_iff.mp hnear
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
    let W := Metric.ball (z : ℝ) r
    have hWord : W.OrdConnected := by
      simpa only [W, Real.ball_eq_Ioo] using (ordConnected_Ioo : (Ioo ((z : ℝ) - r) (z + r)).OrdConnected)
    refine ⟨W, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
    filter_upwards [hU] with e he
    have ha (h : ℝ) (hh : h ∈ W) : AnalyticAt ℝ F (e, h) ∧ energyJet (m z) F (e, h) ≠ 0 :=
      huv ⟨he, hrV hh⟩
    have hslice (h : ℝ) (hh : h ∈ W) : AnalyticAt ℝ (fun x => F (e, x)) h :=
      (ha h hh).1.comp (analyticAt_const.prod analyticAt_id)
    apply encard_zeros_le_of_iteratedDeriv_ne_zero hWord (m := m z)
    · intro j _ h hh
      rw [iteratedDeriv_eq_iterate]
      exact ((hslice h hh).iterated_deriv j).continuousAt.continuousWithinAt
    · exact fun h hh => energyJet_eq_iteratedDeriv (ha h hh).1 _ ▸ (ha h hh).2
  choose W hW hzW hcount using hwindow
  let L := K \ ⋃ z : s, W z
  have hL : IsCompact L := hK.diff (isOpen_iUnion hW)
  have hfree : ∀ᶠ e : ℝ in 𝓝 0, ∀ h ∈ L, F (e, h) ≠ 0 := by
    apply hL.eventually_forall_of_forall_eventually
    intro h hh
    apply (hF h hh.1).continuousAt.eventually_ne
    rw [show F (0, h) = M h from hbase (hKJ hh.1)]
    intro hzero
    exact hh.2 (mem_iUnion.2 ⟨⟨h, hZ.mem_toFinset.mpr ⟨hh.1, hzero⟩⟩, hzW _⟩)
  filter_upwards [hfree, eventually_all.mpr hcount] with e hefree hecount
  let A := fun z : s => {h ∈ W z | F (e, h) = 0}
  have hcover : {h ∈ K | F (e, h) = 0} ⊆ ⋃ z, A z := by
    intro h hh
    have hmem : h ∈ ⋃ z, W z := by
      by_contra hn
      exact hefree h ⟨hh.1, hn⟩ hh.2
    obtain ⟨z, hz⟩ := mem_iUnion.mp hmem
    exact mem_iUnion.mpr ⟨z, hz, hh.2⟩
  calc
    _ ≤ (⋃ z, A z).encard := encard_le_encard hcover
    _ ≤ ∑ z, (A z).encard := encard_iUnion_le_of_fintype A
    _ ≤ ∑ z : s, (m z : ℕ∞) := Finset.sum_le_sum (fun z _ => hecount z)
    _ = (zeroOrderCount M K : ℕ∞) := by
      rw [← Nat.cast_sum, Finset.sum_coe_sort, zeroOrderCount, finsum_mem_eq_finite_toFinset_sum _ hZ]

end SingleResidueQuartic
