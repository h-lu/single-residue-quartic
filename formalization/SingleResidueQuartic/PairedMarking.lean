module

public import SingleResidueQuartic.PolynomialResidue
import Mathlib.Algebra.MvPolynomial.CommRing

/-! The paired marking in §2 of v1.0.1 lives in two independent complex planes.
The three marking equations have a local holomorphic graph over common energy. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Filter MvPolynomial
open scoped Topology

abbrev PairedPlane := Plane × Plane
abbrev PairedPolynomial := MvPolynomial (Fin 2 ⊕ Fin 2) ℂ

/-- Conjugate coefficients, not variables. -/
def conjugatePolynomial (F : PlanePolynomial) : PlanePolynomial :=
  MvPolynomial.map (starRingEnd ℂ) F

theorem eval_conjugatePolynomial (F : PlanePolynomial) (q : Plane) :
    evalPlane (conjugatePolynomial F) (star q) = star (evalPlane F q) := by
  have hcoords : planeCoordinates (star q) = (starRingEnd ℂ) ∘ planeCoordinates q := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [planeCoordinates]
    · simp [planeCoordinates, Fin.cases_succ]
  unfold evalPlane conjugatePolynomial
  rw [hcoords, ← map_eval]
  rfl

theorem conjugatePolynomial_totalDegree (F : PlanePolynomial) :
    (conjugatePolynomial F).totalDegree = F.totalDegree := by
  unfold conjugatePolynomial totalDegree
  rw [support_map_of_injective _ (starRingEnd ℂ).injective]

theorem conjugatePolynomial_denominator {S H : PlanePolynomial}
    (hH : conjugatePolynomial H = H) :
    conjugatePolynomial (polynomialDenominator S H) =
      polynomialDenominator (conjugatePolynomial S) H := by
  unfold conjugatePolynomial at hH ⊢
  simp only [polynomialDenominator, map_sub, map_mul, ← pderiv_map, hH]

theorem conjugatePolynomial_ofReal (H : MvPolynomial (Fin 2) ℝ) :
    conjugatePolynomial (MvPolynomial.map Complex.ofRealHom H) = MvPolynomial.map Complex.ofRealHom H := by
  ext m
  simp [conjugatePolynomial, coeff_map]

/-- The four coordinates are ordered by the unprimed and primed blocks. -/
def pairedCoordinates : PairedPlane →L[ℂ] (Fin 2 ⊕ Fin 2 → ℂ) :=
  ContinuousLinearMap.pi (Sum.elim
    (fun i => (ContinuousLinearMap.proj i).comp
      (planeCoordinates.comp (ContinuousLinearMap.fst ℂ Plane Plane)))
    (fun i => (ContinuousLinearMap.proj i).comp
      (planeCoordinates.comp (ContinuousLinearMap.snd ℂ Plane Plane))))

def evalPaired (F : PairedPolynomial) (q : PairedPlane) : ℂ :=
  eval (pairedCoordinates q) F

theorem analyticAt_evalPaired (F : PairedPolynomial) (q : PairedPlane) :
    AnalyticAt ℂ (evalPaired F) q :=
  (AnalyticOnNhd.eval_continuousLinearMap pairedCoordinates F) q (Set.mem_univ q)

@[simp] theorem evalPaired_rename_left (F : PlanePolynomial) (q : PairedPlane) :
    evalPaired (rename Sum.inl F) q = evalPlane F q.1 := by
  rw [evalPaired, eval_rename]
  rfl

@[simp] theorem evalPaired_rename_right (F : PlanePolynomial) (q : PairedPlane) :
    evalPaired (rename Sum.inr F) q = evalPlane F q.2 := by
  rw [evalPaired, eval_rename]
  rfl

/-- The polynomial for equality of the two energy coordinates. -/
def pairedEnergyEquation (H : PlanePolynomial) : PairedPolynomial :=
  rename Sum.inl H - rename Sum.inr H

def IsPairedMark (S H : PlanePolynomial) (q : PairedPlane) : Prop :=
  evalPlane S q.1 = 0 ∧ evalPlane (conjugatePolynomial S) q.2 = 0 ∧
    evalPlane H q.1 = evalPlane H q.2

theorem isPairedMark_iff_eval (S H : PlanePolynomial) (q : PairedPlane) :
    IsPairedMark S H q ↔ evalPaired (rename Sum.inl S) q = 0 ∧
      evalPaired (rename Sum.inr (conjugatePolynomial S)) q = 0 ∧
      evalPaired (pairedEnergyEquation H) q = 0 := by
  have h : evalPaired (pairedEnergyEquation H) q = evalPaired (rename Sum.inl H) q -
      evalPaired (rename Sum.inr H) q := by simp [evalPaired, pairedEnergyEquation]
  simp [IsPairedMark, h, sub_eq_zero]

theorem paired_energy_degree_le (H : PlanePolynomial) :
    (pairedEnergyEquation H).totalDegree ≤ H.totalDegree :=
  (totalDegree_sub _ _).trans (max_le (totalDegree_rename_le _ _) (totalDegree_rename_le _ _))

/-- A parametrization and its inverse on the germ of the common zero set
of the first three equations. The inverse is the (unprimed) energy. -/
structure PairedEnergyChart (S H : PlanePolynomial) (a : ℂ) (q : PairedPlane) where
  toFun : ℂ → PairedPlane
  at_center : toFun a = q
  analyticAt : AnalyticAt ℂ toFun a
  eventually_mark : ∀ᶠ t in 𝓝 a, IsPairedMark S H (toFun t) ∧ evalPlane H (toFun t).1 = t
  eventually_unique : ∀ᶠ w in 𝓝 q, IsPairedMark S H w → toFun (evalPlane H w.1) = w

/-- The two round-one inverse coordinates give the common-energy graph and
its local uniqueness, including at pairs off the real diagonal. -/
theorem exists_pairedEnergyChart {S H : PlanePolynomial} {q : PairedPlane} {a : ℂ}
    (hq : IsPairedMark S H q) (ha : evalPlane H q.1 = a)
    (hV : evalPlane (polynomialDenominator S H) q.1 ≠ 0)
    (hV' : evalPlane (polynomialDenominator (conjugatePolynomial S) H) q.2 ≠ 0) :
    Nonempty (PairedEnergyChart S H a q) := by
  obtain ⟨G, hGq, hG, hr, hl⟩ := exists_analytic_marked_coordinates
    (analyticAt_evalPlane S q.1) (analyticAt_evalPlane H q.1) (eval_polynomialDenominator S H q.1 ▸ hV)
  obtain ⟨G', hG'q, hG', hr', hl'⟩ := exists_analytic_marked_coordinates
    (analyticAt_evalPlane (conjugatePolynomial S) q.2) (analyticAt_evalPlane H q.2)
    (eval_polynomialDenominator (conjugatePolynomial S) H q.2 ▸ hV')
  rw [hq.1, ha] at hGq hG hr
  rw [hq.2.1, ← hq.2.2, ha] at hG'q hG' hr'
  have hs : AnalyticAt ℂ (fun t : ℂ => ((0 : ℂ), t)) a := analyticAt_const.prod analyticAt_id
  refine ⟨⟨fun t => (G (0, t), G' (0, t)), Prod.ext hGq hG'q,
    (hG.comp hs).prod (hG'.comp hs), ?_, ?_⟩⟩
  · filter_upwards [hs.continuousAt.tendsto.eventually hr, hs.continuousAt.tendsto.eventually hr']
      with t ht ht'
    have hE := congrArg Prod.snd ht
    exact ⟨⟨congrArg Prod.fst ht, congrArg Prod.fst ht', hE.trans (congrArg Prod.snd ht').symm⟩, hE⟩
  · filter_upwards [continuous_fst.continuousAt.eventually hl,
      continuous_snd.continuousAt.eventually hl'] with w hw hw' hm
    exact Prod.ext (by simpa only [hm.1] using hw) (by simpa only [hm.2.1, ← hm.2.2] using hw')

private theorem reflected_mark {S H : PlanePolynomial} (hH : conjugatePolynomial H = H)
    {q : Plane} {a : ℂ} (hS : evalPlane S q = 0) (ha : evalPlane H q = a) :
    evalPlane (conjugatePolynomial S) (star q) = 0 ∧ evalPlane H (star q) = star a := by
  rw [eval_conjugatePolynomial, hS, star_zero]
  exact ⟨rfl, by rw [← hH, eval_conjugatePolynomial, ha]⟩

/-- On the complex energy germ the primed branch is the reflected unprimed
branch `t ↦ conj (z (conj t))`, not the pointwise conjugate at complex `t`. -/
theorem PairedEnergyChart.eventually_reflection {S H : PlanePolynomial} {a : ℝ} {q : Plane}
    (G : PairedEnergyChart S H (a : ℂ) (q, star q)) (hH : conjugatePolynomial H = H) :
    ∀ᶠ t in 𝓝 (a : ℂ), (G.toFun t).2 = star (G.toFun (star t)).1 := by
  have hstar : Tendsto (star : ℂ → ℂ) (𝓝 (a : ℂ)) (𝓝 (a : ℂ)) := by
    simpa only [Complex.star_def, Complex.conj_ofReal] using
      (continuous_star : Continuous (star : ℂ → ℂ)).tendsto (a : ℂ)
  have hpair : Tendsto (fun t => ((G.toFun t).1, star (G.toFun (star t)).1))
      (𝓝 (a : ℂ)) (𝓝 (q, star q)) := by
    have hleft : Tendsto (fun t => (G.toFun t).1) (𝓝 (a : ℂ)) (𝓝 q) := by
      simpa only [G.at_center] using G.analyticAt.continuousAt.fst.tendsto
    rw [nhds_prod_eq]
    exact hleft.prodMk (continuous_star.tendsto q |>.comp (hleft.comp hstar))
  filter_upwards [G.eventually_mark, hstar.eventually G.eventually_mark,
    hpair.eventually G.eventually_unique] with t ht hconj huniq
  obtain ⟨hs, he⟩ := reflected_mark hH hconj.1.1 hconj.2
  have he' : evalPlane H (star (G.toFun (star t)).1) = t := by simpa using he
  have heq := huniq ⟨ht.1.1, hs, ht.2.trans he'.symm⟩
  simpa only [ht.2] using congrArg Prod.snd heq

/-- At a real energy, the ordered pair is precisely the given real-analytic
mark and its conjugate. Only continuity of that marking is needed here. -/
theorem exists_real_pairedEnergyChart {S H : PlanePolynomial} {a : ℝ} {z : ℝ → Plane}
    (hH : conjugatePolynomial H = H) (hz : ContinuousAt z a)
    (hmark : ∀ᶠ h : ℝ in 𝓝 a, evalPlane S (z h) = 0 ∧ evalPlane H (z h) = (h : ℂ))
    (hV : evalPlane (polynomialDenominator S H) (z a) ≠ 0) :
    ∃ G : PairedEnergyChart S H (a : ℂ) (z a, star (z a)),
      ∀ᶠ h : ℝ in 𝓝 a, G.toFun (h : ℂ) = (z h, star (z h)) := by
  have hm (h : ℝ) (hh : evalPlane S (z h) = 0 ∧ evalPlane H (z h) = (h : ℂ)) :
      IsPairedMark S H (z h, star (z h)) := by
    obtain ⟨hs, he⟩ := reflected_mark hH hh.1 hh.2
    exact ⟨hh.1, hs, hh.2.trans (by simpa using he.symm)⟩
  have hV' : evalPlane (polynomialDenominator (conjugatePolynomial S) H) (star (z a)) ≠ 0 := by
    rw [← conjugatePolynomial_denominator hH, eval_conjugatePolynomial]
    intro h
    apply hV
    simpa using congrArg (star : ℂ → ℂ) h
  obtain ⟨G⟩ := exists_pairedEnergyChart (hm a hmark.self_of_nhds) hmark.self_of_nhds.2 hV hV'
  refine ⟨G, ?_⟩
  have hpair : ContinuousAt (fun h => (z h, star (z h))) a := hz.prodMk hz.star
  filter_upwards [hmark, hpair.eventually G.eventually_unique] with h hh hu
  simpa only [hh.2] using hu (hm h hh)

end SingleResidueQuartic
