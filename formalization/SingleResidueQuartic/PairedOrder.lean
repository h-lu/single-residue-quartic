module

public import SingleResidueQuartic.PairedMarking
public import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Analytic.Order
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

/-! The level polynomial in (2.1) and its order on the common-energy graph.
The proof does not assume the residue is nonzero, only transversality. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Filter MvPolynomial
open scoped Topology

/-- Absorb the constant `μ` into the coefficients of the numerator one-form. -/
def normalizedNumerator (μ : ℂ) (P Q H : PlanePolynomial) : PlanePolynomial :=
  C μ * polynomialNumerator P Q H

theorem normalizedNumerator_eq (μ : ℂ) (P Q H : PlanePolynomial) :
    normalizedNumerator μ P Q H = polynomialNumerator (C μ * P) (C μ * Q) H := by
  unfold normalizedNumerator polynomialNumerator
  rw [mul_sub, mul_assoc, mul_assoc]

theorem normalizedNumerator_degree_le (μ : ℂ) (P Q H : PlanePolynomial) :
    (normalizedNumerator μ P Q H).totalDegree ≤ (polynomialNumerator P Q H).totalDegree := by
  simpa only [normalizedNumerator, totalDegree_C, zero_add] using
    totalDegree_mul (C μ) (polynomialNumerator P Q H)

/-- The fourth polynomial of (2.1). The two blocks of variables are independent. -/
def pairedLevel (U V : PlanePolynomial) (c : ℝ) : PairedPolynomial :=
  rename Sum.inl U * rename Sum.inr (conjugatePolynomial V) +
    rename Sum.inl V * rename Sum.inr (conjugatePolynomial U) -
    C (2 * (c : ℂ)) * (rename Sum.inl V * rename Sum.inr (conjugatePolynomial V))

/-- The holomorphic denominator-clearing factor `2VV#` on the paired plane. -/
def pairedLevelFactor (V : PlanePolynomial) (w : PairedPlane) : ℂ :=
  2 * evalPlane V w.1 * evalPlane (conjugatePolynomial V) w.2

/-- The mean of the two normalized residues minus the prescribed real level. -/
def pairedResidueLevel (U V : PlanePolynomial) (c : ℝ) (w : PairedPlane) : ℂ :=
  (evalPlane U w.1 / evalPlane V w.1 +
    evalPlane (conjugatePolynomial U) w.2 / evalPlane (conjugatePolynomial V) w.2) / 2 - c

def realResidueLevel (U V : PlanePolynomial) (c : ℝ) (q : Plane) : ℝ :=
  (evalPlane U q / evalPlane V q).re - c

/-- The real level in the bridge is the real part of `μ` times the actual
one-variable residue of the restricted differential, minus `c`. -/
theorem realResidueLevel_eq_marked_fiber_residue {P Q S H : PlanePolynomial}
    {γ : ℂ → Plane} {b : ℂ} (μ : ℂ) (c : ℝ)
    (hγ : AnalyticAt ℂ γ b) (hγ' : deriv γ b ≠ 0) (hS : evalPlane S (γ b) = 0)
    (hlevel : (evalPlane H ∘ γ) =ᶠ[𝓝 b] fun _ => evalPlane H (γ b))
    (hV : evalPlane (polynomialDenominator S H) (γ b) ≠ 0) :
    realResidueLevel (normalizedNumerator μ P Q H) (polynomialDenominator S H) c (γ b) =
      (μ * TauCeti.Contour.residue (fiberPullback (evalPlane P) (evalPlane Q) (evalPlane S) γ) b).re - c := by
  have hformula := (marked_fiber_residue hγ hγ' (analyticAt_evalPlane P _) (analyticAt_evalPlane Q _)
    (analyticAt_evalPlane S _) (analyticAt_evalPlane H _) hS hlevel
    (eval_polynomialDenominator S H (γ b) ▸ hV)).2.1
  rw [← eval_polynomialNumerator, ← eval_polynomialDenominator] at hformula
  rw [realResidueLevel, hformula]
  simp [evalPlane, normalizedNumerator, mul_div_assoc]

theorem eval_pairedLevel (U V : PlanePolynomial) (c : ℝ) (w : PairedPlane) :
    evalPaired (pairedLevel U V c) w =
      evalPlane U w.1 * evalPlane (conjugatePolynomial V) w.2 +
      evalPlane V w.1 * evalPlane (conjugatePolynomial U) w.2 -
      2 * (c : ℂ) * (evalPlane V w.1 * evalPlane (conjugatePolynomial V) w.2) := by
  have hleft (F : PlanePolynomial) : eval (pairedCoordinates w) (rename Sum.inl F) = evalPlane F w.1 :=
    evalPaired_rename_left F w
  have hright (F : PlanePolynomial) : eval (pairedCoordinates w) (rename Sum.inr F) = evalPlane F w.2 :=
    evalPaired_rename_right F w
  simp only [pairedLevel, evalPaired, eval_sub, eval_add, eval_mul, eval_C, hleft, hright]

theorem pairedLevel_degree_le {U V : PlanePolynomial} (c : ℝ) {r : ℕ}
    (hU : U.totalDegree ≤ r) (hV : V.totalDegree ≤ r) : (pairedLevel U V c).totalDegree ≤ 2 * r := by
  have left_le (F : PlanePolynomial) : (rename Sum.inl F : PairedPolynomial).totalDegree ≤ F.totalDegree :=
    totalDegree_rename_le _ _
  have right_le (F : PlanePolynomial) :
      (rename Sum.inr (conjugatePolynomial F) : PairedPolynomial).totalDegree ≤ F.totalDegree :=
    (totalDegree_rename_le _ _).trans_eq (conjugatePolynomial_totalDegree F)
  have mul_le (F G : PlanePolynomial) (hF : F.totalDegree ≤ r) (hG : G.totalDegree ≤ r) :
      (rename Sum.inl F * rename Sum.inr (conjugatePolynomial G) : PairedPolynomial).totalDegree ≤ 2 * r := by
    rw [two_mul]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add ((left_le F).trans hF) ((right_le G).trans hG))
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_add _ _).trans (max_le (mul_le U V hU hV) (mul_le V U hV hU))
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact mul_le V V hV hV)

theorem pairedLevel_factorization (U V : PlanePolynomial) (c : ℝ) (w : PairedPlane)
    (hV : evalPlane V w.1 ≠ 0) (hV' : evalPlane (conjugatePolynomial V) w.2 ≠ 0) :
    evalPaired (pairedLevel U V c) w = pairedLevelFactor V w * pairedResidueLevel U V c w := by
  rw [eval_pairedLevel, pairedLevelFactor, pairedResidueLevel]
  field_simp

theorem pairedResidueLevel_real (U V : PlanePolynomial) (c : ℝ) (q : Plane) :
    pairedResidueLevel U V c (q, star q) = (realResidueLevel U V c q : ℂ) := by
  rw [pairedResidueLevel, realResidueLevel]
  simp only [eval_conjugatePolynomial, Complex.ofReal_sub]
  have h : star (evalPlane U q) / star (evalPlane V q) = star (evalPlane U q / evalPlane V q) :=
    (map_div₀ (starRingEnd ℂ) _ _).symm
  rw [h, Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- On the real marking, `L` equals `2VV#` times `Re(μR) - c` with the
normalization absorbed in `U`. -/
theorem pairedLevel_real (U V : PlanePolynomial) (c : ℝ) (q : Plane) (hV : evalPlane V q ≠ 0) :
    evalPaired (pairedLevel U V c) (q, star q) =
      pairedLevelFactor V (q, star q) * (realResidueLevel U V c q : ℂ) := by
  rw [pairedLevel_factorization U V c (q, star q) hV, pairedResidueLevel_real]
  rwa [eval_conjugatePolynomial, star_ne_zero]

/-- The real formula written with the displacement: `L = 2VV# · (M/u)`. -/
theorem pairedLevel_eq_displacement_div (U V : PlanePolynomial) (c : ℝ) (q : Plane) {u M : ℝ}
    (hV : evalPlane V q ≠ 0) (hu : u ≠ 0) (hM : M = u * realResidueLevel U V c q) :
    evalPaired (pairedLevel U V c) (q, star q) = pairedLevelFactor V (q, star q) * ((M / u : ℝ) : ℂ) := by
  rw [pairedLevel_real U V c q hV, hM, mul_comm u, mul_div_cancel_right₀ _ hu]

theorem analyticAt_realResidueLevel {U V : PlanePolynomial} {c : ℝ} {z : ℝ → Plane} {a : ℝ}
    (hz : AnalyticAt ℝ z a) (hV : evalPlane V (z a) ≠ 0) :
    AnalyticAt ℝ (fun t => realResidueLevel U V c (z t)) a := by
  have hU := ((analyticAt_evalPlane U (z a)).restrictScalars (𝕜 := ℝ)).comp hz
  have hV_at := ((analyticAt_evalPlane V (z a)).restrictScalars (𝕜 := ℝ)).comp hz
  exact ((Complex.reCLM.analyticAt _).comp (hU.fun_div hV_at hV)).fun_sub analyticAt_const

private theorem order_of_holomorphic_extension {F : ℂ → ℂ} {f : ℝ → ℝ} {a : ℝ}
    (hF : AnalyticAt ℂ F a) (hf : AnalyticAt ℝ f a)
    (h : ∀ᶠ t : ℝ in 𝓝 a, F t = (f t : ℂ)) : analyticOrderAt F (a : ℂ) = analyticOrderAt f a := by
  calc
    analyticOrderAt F (a : ℂ) = analyticOrderAt (fun t : ℝ => F t) a :=
      hF.analyticOrderAt_comp_ofReal.symm
    _ = analyticOrderAt (fun t : ℝ => (f t : ℂ)) a := analyticOrderAt_congr h
    _ = analyticOrderAt f a :=
      ((Complex.ofRealCLM.analyticAt _).comp hf).analyticOrderAt_eq_of_isTheta hf
        (Asymptotics.IsTheta.of_norm_eventuallyEq_norm (Eventually.of_forall fun t => by simp))

/-- Multiplicity is preserved on the paired graph. The two factors discarded
are the holomorphic unit `2VV#` and the real analytic unit `u`. -/
theorem pairedLevel_analyticOrderAt {S H U V : PlanePolynomial} {c a : ℝ} {z : ℝ → Plane}
    {u M : ℝ → ℝ} (G : PairedEnergyChart S H (a : ℂ) (z a, star (z a)))
    (hreal : ∀ᶠ t : ℝ in 𝓝 a, G.toFun t = (z t, star (z t)))
    (hz : AnalyticAt ℝ z a) (hV : evalPlane V (z a) ≠ 0)
    (hu : AnalyticAt ℝ u a) (hu0 : u a ≠ 0)
    (hM : M =ᶠ[𝓝 a] fun t => u t * realResidueLevel U V c (z t)) :
    analyticOrderAt (evalPaired (pairedLevel U V c) ∘ G.toFun) (a : ℂ) = analyticOrderAt M a := by
  let F : ℂ → ℂ := pairedLevelFactor V ∘ G.toFun
  let R : ℂ → ℂ := pairedResidueLevel U V c ∘ G.toFun
  have hleft := ((ContinuousLinearMap.fst ℂ Plane Plane).analyticAt _).comp G.analyticAt
  have hright := ((ContinuousLinearMap.snd ℂ Plane Plane).analyticAt _).comp G.analyticAt
  have hvl := (analyticAt_evalPlane V _).comp hleft
  have hvr := (analyticAt_evalPlane (conjugatePolynomial V) _).comp hright
  have hl : evalPlane V (G.toFun a).1 ≠ 0 := by simpa only [G.at_center] using hV
  have hr : evalPlane (conjugatePolynomial V) (G.toFun a).2 ≠ 0 := by
    simpa only [G.at_center, eval_conjugatePolynomial, star_ne_zero] using hV
  have hF : AnalyticAt ℂ F (a : ℂ) := (analyticAt_const.fun_mul hvl).fun_mul hvr
  have hF0 : F a ≠ 0 := mul_ne_zero (mul_ne_zero _root_.two_ne_zero hl) hr
  have hR : AnalyticAt ℂ R (a : ℂ) := by
    have hlU := (analyticAt_evalPlane U _).comp hleft
    have hrU := (analyticAt_evalPlane (conjugatePolynomial U) _).comp hright
    exact (((hlU.fun_div hvl hl).fun_add (hrU.fun_div hvr hr)).fun_div analyticAt_const
      _root_.two_ne_zero).fun_sub analyticAt_const
  have hfac : (evalPaired (pairedLevel U V c) ∘ G.toFun) =ᶠ[𝓝 (a : ℂ)] (F * R) := by
    filter_upwards [hvl.continuousAt.eventually_ne hl, hvr.continuousAt.eventually_ne hr] with t hlt hrt
    exact pairedLevel_factorization U V c (G.toFun t) hlt hrt
  have hrealR : ∀ᶠ t : ℝ in 𝓝 a, R t = (realResidueLevel U V c (z t) : ℂ) := by
    filter_upwards [hreal] with t ht
    exact (congrArg (pairedResidueLevel U V c) ht).trans (pairedResidueLevel_real U V c (z t))
  have hRreal := analyticAt_realResidueLevel (U := U) (c := c) hz hV
  calc
    _ = analyticOrderAt (F * R) (a : ℂ) := analyticOrderAt_congr hfac
    _ = analyticOrderAt R (a : ℂ) := by
      rw [analyticOrderAt_mul hF hR, hF.analyticOrderAt_eq_zero.2 hF0, zero_add]
    _ = analyticOrderAt (fun t => realResidueLevel U V c (z t)) a :=
      order_of_holomorphic_extension hR hRreal hrealR
    _ = analyticOrderAt M a := by
      rw [analyticOrderAt_congr hM, analyticOrderAt_fun_mul hu hRreal,
        hu.analyticOrderAt_eq_zero.2 hu0, zero_add]

/-- The paired-level germ at any energy of the representation. An open
real neighborhood is used, so this includes both endpoints of each compact
subinterval. Finite order uses the paper's nonidentity assumption on `J`. -/
theorem exists_pairedLevel_at_energy {P Q S H : PlanePolynomial} {μ : ℂ} {c : ℝ}
    {z : ℝ → Plane} {u M : ℝ → ℝ} {J : Set ℝ} {a : ℝ}
    (hH : conjugatePolynomial H = H) (hJ : IsOpen J) (hJconn : IsPreconnected J) (ha : a ∈ J)
    (hz : AnalyticOnNhd ℝ z J) (hu : AnalyticOnNhd ℝ u J) (hupos : ∀ t ∈ J, 0 < u t)
    (hmark : ∀ t : ℝ, t ∈ J → evalPlane S (z t) = 0 ∧ evalPlane H (z t) = (t : ℂ) ∧
      evalPlane (polynomialDenominator S H) (z t) ≠ 0)
    (hM : Set.EqOn M (fun t => u t *
      realResidueLevel (normalizedNumerator μ P Q H) (polynomialDenominator S H) c (z t)) J)
    (hMne : ∃ t ∈ J, M t ≠ 0) :
    ∃ G : PairedEnergyChart S H (a : ℂ) (z a, star (z a)),
      (∀ᶠ t : ℝ in 𝓝 a, G.toFun t = (z t, star (z t))) ∧
      analyticOrderAt (evalPaired (pairedLevel (normalizedNumerator μ P Q H)
        (polynomialDenominator S H) c) ∘ G.toFun) (a : ℂ) = analyticOrderAt M a ∧
      analyticOrderAt M a ≠ ⊤ := by
  have hnear (t : ℝ) (ht : t ∈ J) : ∀ᶠ s : ℝ in 𝓝 t, s ∈ J := hJ.mem_nhds ht
  have hM_at : AnalyticOnNhd ℝ M J := fun t ht =>
    ((hu t ht).fun_mul (analyticAt_realResidueLevel (hz t ht) (hmark t ht).2.2)).congr
      ((hnear t ht).mono (fun s hs => (hM hs).symm))
  obtain ⟨G, hGreal⟩ := exists_real_pairedEnergyChart hH (hz a ha).continuousAt
    ((hnear a ha).mono (fun t ht => ⟨(hmark t ht).1, (hmark t ht).2.1⟩)) (hmark a ha).2.2
  obtain ⟨b, hb, hbne⟩ := hMne
  refine ⟨G, hGreal, ?_, hM_at.analyticOrderAt_ne_top_of_isPreconnected hJconn hb ha ?_⟩
  · exact pairedLevel_analyticOrderAt G hGreal (hz a ha) (hmark a ha).2.2 (hu a ha)
      (hupos a ha).ne' ((hnear a ha).mono (fun t ht => hM ht))
  · rw [(hM_at b hb).analyticOrderAt_eq_zero.2 hbne]
    exact ENat.zero_ne_top

end SingleResidueQuartic
