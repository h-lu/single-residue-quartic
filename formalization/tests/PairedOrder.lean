module

import SingleResidueQuartic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open SingleResidueQuartic Filter MvPolynomial
open scoped Topology

noncomputable section

private def H : PlanePolynomial := X 0
private def S : PlanePolynomial := X 1 - C Complex.I
private def Q : PlanePolynomial := 1 - C Complex.I * (1 + X 0 ^ 2)
private def U : PlanePolynomial := normalizedNumerator Complex.I 0 Q H
private def V : PlanePolynomial := polynomialDenominator S H
private def L : PairedPolynomial := pairedLevel U V 1
private def z (t : ℝ) : Plane := ((t : ℂ), Complex.I)

private theorem eval_V (w : Plane) : evalPlane V w = -1 := by
  simp [evalPlane, V, polynomialDenominator, H, S]

private theorem eval_U (t : ℝ) : evalPlane U (z t) = -Complex.I * (1 - Complex.I * (1 + (t : ℂ) ^ 2)) := by
  simp [evalPlane, U, normalizedNumerator, polynomialNumerator, H, Q, planeCoordinates, z]
  ring

private theorem real_level (t : ℝ) : realResidueLevel U V 1 (z t) = t ^ 2 := by
  rw [realResidueLevel, eval_U, eval_V]
  have h : -Complex.I * (1 - Complex.I * (1 + (t : ℂ) ^ 2)) / (-1) =
      (1 + (t : ℂ) ^ 2) + Complex.I := by
    rw [div_neg, div_one]
    calc
      _ = (-Complex.I) * Complex.I * (1 + (t : ℂ) ^ 2) + Complex.I := by ring
      _ = _ := by simp [Complex.I_mul_I]
  rw [h, ← Complex.ofReal_pow, Complex.add_re, Complex.I_re, add_zero, Complex.add_re,
    Complex.one_re, Complex.ofReal_re]
  ring

private def J : Set ℝ := Set.Ioo (-1) 2
private def M (t : ℝ) : ℝ := 3 * t ^ 2

private theorem hmark (t : ℝ) (_ : t ∈ J) : evalPlane S (z t) = 0 ∧
    evalPlane H (z t) = (t : ℂ) ∧ evalPlane V (z t) ≠ 0 := by
  refine ⟨?_, ?_, by rw [eval_V]; exact neg_ne_zero.mpr one_ne_zero⟩
  · have hY : planeCoordinates (z t) 1 = Complex.I := by
      change planeCoordinates (z t) (Fin.succ (0 : Fin 1)) = Complex.I
      rw [planeCoordinates, ContinuousLinearMap.pi_apply, Fin.cases_succ]
      rfl
    simp [S, evalPlane, hY]
  · simp [H, evalPlane, z, planeCoordinates]

private theorem hz : AnalyticOnNhd ℝ z J := fun t _ =>
  (Complex.ofRealCLM.analyticAt t).prod analyticAt_const

private theorem hu : AnalyticOnNhd ℝ (fun _ : ℝ => (3 : ℝ)) J := fun _ _ => analyticAt_const

private theorem hM : Set.EqOn M (fun t => 3 * realResidueLevel U V 1 (z t)) J := by
  intro t _
  change 3 * t ^ 2 = 3 * realResidueLevel U V 1 (z t)
  rw [real_level]

/-- The pair is off the diagonal and the left endpoint of `[0,1]` is a double
zero. Here `μ = i`, `c = 1`, `u = 3`, and the representation holds on `(-1,2)`. -/
private theorem double_at_endpoint :
    ∃ G : PairedEnergyChart S H (0 : ℂ) (z 0, star (z 0)),
      analyticOrderAt (evalPaired L ∘ G.toFun) (0 : ℂ) = 2 ∧
      G.toFun 0 = ((0, Complex.I), (0, -Complex.I)) ∧
      ∀ᶠ t : ℝ in 𝓝 0, evalPaired L (G.toFun t) = (2 : ℂ) * (t : ℂ) ^ 2 := by
  obtain ⟨G, hreal, hord, _⟩ := exists_pairedLevel_at_energy (P := 0) (Q := Q) (z := z)
    (by simp [H, conjugatePolynomial]) isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (a := (0 : ℝ)) (by norm_num [J]) hz hu (by intro t ht; norm_num) hmark hM
    ⟨1, by norm_num [J], by norm_num [M]⟩
  have hid : analyticOrderAt (fun t : ℝ => t) 0 = 1 :=
    analyticAt_id.analyticOrderAt_eq_one_of_zero_deriv_ne_zero rfl (by simp)
  have hsq : analyticOrderAt (fun t : ℝ => t ^ 2) 0 = 2 := by
    have hp := analyticOrderAt_pow (f := fun t : ℝ => t) (z₀ := (0 : ℝ)) analyticAt_id 2
    rw [hid] at hp
    convert hp using 1
    norm_num [nsmul_eq_mul]
  have hdouble : analyticOrderAt M 0 = 2 := by
    unfold M
    rw [analyticOrderAt_fun_const_mul (analyticAt_id.pow 2), hsq]
    norm_num
  refine ⟨G, hord.trans hdouble, ?_, ?_⟩
  · simpa [z, Prod.star_def, Complex.star_def, Complex.conj_I] using G.at_center
  · filter_upwards [hreal] with t ht
    change evalPaired (pairedLevel U V 1) (G.toFun t) = _
    rw [ht, pairedLevel_real U V 1 (z t) (by simp [eval_V]), real_level, pairedLevelFactor,
      eval_conjugatePolynomial, eval_V, Complex.ofReal_pow]
    simp

/-- A nonzero small common shift gives two distinct isolated pairs, not
just one pair of multiplicity two. -/
example : ∃ η : ℝ, 0 < η ∧ ∀ δ : ℂ, δ ≠ 0 → ‖δ‖ < η →
    ∃ T : Finset PairedPlane, T.card = 2 ∧ ∀ w ∈ T, IsPairedMark S H w ∧ evalPaired L w = δ ∧
      (∀ᶠ v in 𝓝 w, IsPairedMark S H v → evalPaired L v = δ → v = w) ∧
      PaperLib.AlgebraicGeometry.AffineSpace.IsIsolatedZero ℂ (pairedShiftSystem S H L δ)
        (pairedAffineCoordinates w) := by
  obtain ⟨G, hord, _, _⟩ := double_at_endpoint
  have h0 : evalPaired L (z 0, star (z 0)) = 0 := by
    simpa only [Function.comp_apply, G.at_center] using
      apply_eq_zero_of_analyticOrderAt_ne_zero (hord.trans_ne (by decide))
  obtain ⟨_, η, _, hη, _, hshift⟩ := G.exists_isolated_shifted_pairs L h0
    (hord.trans_ne (by decide)) (Filter.univ_mem : Set.univ ∈ 𝓝 (0 : ℂ))
  refine ⟨η, hη, ?_⟩
  intro δ hδ hsmall
  obtain ⟨T, hcard, hT⟩ := hshift δ hδ hsmall
  refine ⟨T, by simpa [analyticOrderNatAt, hord] using hcard, ?_⟩
  intro w hw
  obtain ⟨_, hmark_w, hlevel_w, hiso⟩ := hT w hw
  exact ⟨hmark_w, hlevel_w, hiso, pairedShift_isIsolatedZero hmark_w hlevel_w hiso⟩

/-- The physical-degree consequence applies to the actual closed interval
with its double left endpoint included. The numerator polynomial `P` is zero. -/
example :
    {t ∈ Set.Icc (0 : ℝ) 1 | M t = 0}.Finite ∧
      (∑ᶠ t ∈ {t ∈ Set.Icc (0 : ℝ) 1 | M t = 0}, analyticOrderNatAt M t) ≤ 96 := by
  have hS : S.totalDegree ≤ 2 :=
    (totalDegree_sub_C_le (X 1 : PlanePolynomial) Complex.I).trans (by simp)
  have hX2 : ((X 0 : PlanePolynomial) ^ 2).totalDegree ≤ 2 := by simp
  have hsum : (1 + (X 0 : PlanePolynomial) ^ 2).totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le (by simp) hX2)
  have hmul : (C Complex.I * (1 + (X 0 : PlanePolynomial) ^ 2)).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by simpa using hsum)
  have hQ : Q.totalDegree ≤ 2 := (totalDegree_sub _ _).trans (max_le (by simp) hmul)
  have hbound := real_zeroOrder_sum_le_four_degree_bound (P := 0) (Q := Q) (D := 2)
    (by simp [H, conjugatePolynomial]) (isOpen_Ioo (a := (-1 : ℝ)) (b := 2))
    (convex_Ioo _ _).isPreconnected hz hu (by intro t ht; norm_num) hmark hM
    ⟨1, by norm_num [J], by norm_num [M]⟩ (Set.Icc 0 1)
    (Set.Icc_subset_Ioo (by norm_num) (by norm_num)) (by simp) hQ hS (by simp [H])
  norm_num at hbound
  exact hbound
