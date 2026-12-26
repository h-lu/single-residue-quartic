module

import SingleResidueQuartic.DiagonalBound
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open SingleResidueQuartic Filter MvPolynomial
open scoped Topology

noncomputable section

-- A real mark, but a genuinely complex denominator polynomial. The level
-- shift is not a change of the parameter or a pairing with another plane.
private def H : PlanePolynomial := X 0
private def S : PlanePolynomial := C Complex.I * (X 1 * (X 1 + 1))
private def Q (c b : ℝ) : PlanePolynomial :=
  C ((c : ℂ) + (b : ℂ) * Complex.I) + (X 0 * (X 0 - 1)) ^ 2
private def U (c b : ℝ) : PlanePolynomial := normalizedNumerator Complex.I 0 (Q c b) H
private def V : PlanePolynomial := polynomialDenominator S H
private def L (c b : ℝ) : PlanePolynomial := diagonalLevel (U c b) V c
private def z (t : ℝ) : Plane := ((t : ℂ), 0)
private def J : Set ℝ := Set.Ioo (-1) 2
private def M (t : ℝ) : ℝ := 3 * (t * (t - 1)) ^ 2

private theorem coord0 (w : Plane) : planeCoordinates w 0 = w.1 := rfl
private theorem coord1 (w : Plane) : planeCoordinates w 1 = w.2 := rfl

private theorem eval_H (w : Plane) : evalPlane H w = w.1 := by
  simp [evalPlane, H, coord0]

private theorem eval_S (w : Plane) : evalPlane S w = Complex.I * (w.2 * (w.2 + 1)) := by
  simp [evalPlane, S, coord1]

private theorem eval_V (t : ℝ) : evalPlane V (z t) = -Complex.I := by
  simp [evalPlane, V, polynomialDenominator, H, S, z, coord1]

private theorem eval_U_div_V (c b t : ℝ) :
    evalPlane (U c b) (z t) / evalPlane V (z t) = evalPlane (Q c b) (z t) := by
  rw [eval_V]
  simp [evalPlane, U, normalizedNumerator, polynomialNumerator, H, Complex.I_ne_zero, mul_comm]

private theorem eval_Q (c b t : ℝ) :
    evalPlane (Q c b) (z t) = ((c + (t * (t - 1)) ^ 2 : ℝ) : ℂ) + (b : ℂ) * Complex.I := by
  simp [evalPlane, Q, coord0, z, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_sub]
  ring

private theorem real_level (c b t : ℝ) : realResidueLevel (U c b) V c (z t) = (t * (t - 1)) ^ 2 := by
  rw [realResidueLevel, eval_U_div_V, eval_Q]
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem H_real : conjugatePolynomial H = H := by simp [H, conjugatePolynomial]

private theorem S_not_real : conjugatePolynomial S ≠ S := by
  intro h
  have hv := eval_conjugatePolynomial S (0, 1)
  rw [h] at hv
  simp [eval_S, Prod.star_def, Complex.conj_I] at hv
  exact Complex.I_ne_zero (by linear_combination hv / 4)

private theorem hmark (t : ℝ) (_ : t ∈ J) : evalPlane S (z t) = 0 ∧
    evalPlane H (z t) = (t : ℂ) ∧ evalPlane V (z t) ≠ 0 := by
  refine ⟨by simp [eval_S, z], by simp [eval_H, z], ?_⟩
  rw [eval_V]
  exact neg_ne_zero.mpr Complex.I_ne_zero

private theorem hreal (t : ℝ) (_ : t ∈ J) : star (z t) = z t := by
  simp [z, Prod.star_def]

private theorem hz : AnalyticOnNhd ℝ z J := fun t _ =>
  (Complex.ofRealCLM.analyticAt t).prod analyticAt_const

private theorem hu : AnalyticOnNhd ℝ (fun _ : ℝ => (3 : ℝ)) J := fun _ _ => analyticAt_const
private theorem hupos (t : ℝ) (_ : t ∈ J) : 0 < (3 : ℝ) := by norm_num

private theorem hM (c b : ℝ) : Set.EqOn M (fun t => 3 * realResidueLevel (U c b) V c (z t)) J := by
  intro t _
  change M t = 3 * realResidueLevel (U c b) V c (z t)
  rw [M, real_level]

private theorem hMne : ∃ t ∈ J, M t ≠ 0 := ⟨1 / 2, by norm_num [J], by norm_num [M]⟩

private theorem hJconn : IsPreconnected J := (convex_Ioo _ _).isPreconnected

private theorem hI : Set.Icc (0 : ℝ) 1 ⊆ J :=
  Set.Icc_subset_Ioo (by norm_num) (by norm_num)

private theorem order_at_endpoint (a : ℝ) (ha : a = 0 ∨ a = 1) : analyticOrderAt M a = 2 := by
  have hf : AnalyticAt ℝ (fun t : ℝ => t * (t - 1)) a :=
    analyticAt_id.fun_mul (analyticAt_id.fun_sub analyticAt_const)
  have hD : deriv (fun t : ℝ => t * (t - 1)) a = 2 * a - 1 := by
    have h := ((hasDerivAt_id a).mul ((hasDerivAt_id a).sub_const 1)).deriv
    change deriv (fun t : ℝ => t * (t - 1)) a = 1 * (a - 1) + a * 1 at h
    rw [h]; ring
  have hzero : a * (a - 1) = 0 := by rcases ha with rfl | rfl <;> norm_num
  have hne : deriv (fun t : ℝ => t * (t - 1)) a ≠ 0 := by
    rw [hD]
    rcases ha with rfl | rfl <;> norm_num
  have horder := hf.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hne
  have hsq : analyticOrderAt (fun t : ℝ => (t * (t - 1)) ^ 2) a = 2 := by
    have hp := analyticOrderAt_pow hf 2
    rw [horder] at hp
    convert hp using 1
    norm_num [nsmul_eq_mul]
  have hpow : AnalyticAt ℝ (fun t : ℝ => (t * (t - 1)) ^ 2) a := hf.pow 2
  unfold M
  rw [analyticOrderAt_fun_const_mul hpow, hsq]
  norm_num

private theorem marked_residue (c b t : ℝ) (ht : t ∈ J) :
    ∃ γ : ℂ → Plane, γ 0 = z t ∧ AnalyticAt ℂ γ 0 ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), evalPlane S (γ w) = w ∧ evalPlane H (γ w) = (t : ℂ)) ∧
      Complex.I * TauCeti.Contour.residue
        (fiberPullback (evalPlane 0) (evalPlane (Q c b)) (evalPlane S) γ) 0 =
        ((c + (t * (t - 1)) ^ 2 : ℝ) : ℂ) + (b : ℂ) * Complex.I := by
  obtain ⟨γ, hγ, han, hcoord, hres⟩ :=
    exists_marked_polynomial_fiber_residue (P := 0) (Q := Q c b) (hmark t ht).1 (hmark t ht).2.2
  refine ⟨γ, hγ, han, ?_, ?_⟩
  · simpa only [(hmark t ht).2.1] using hcoord
  · rw [hres, ← mul_div_assoc, ← eval_Q]
    have heq : evalPlane (U c b) (z t) =
        Complex.I * evalPlane (polynomialNumerator 0 (Q c b) H) (z t) := by
      simp [evalPlane, U, normalizedNumerator]
    rw [← heq]
    exact eval_U_div_V c b t

/-- For c=b=1, the actual residue never vanishes, including at the two
level zeros. For c=b=0 it vanishes at the two double zeros of M. -/
example (t : ℝ) (ht : t ∈ J) :
    ∃ γ : ℂ → Plane, γ 0 = z t ∧
      TauCeti.Contour.residue (fiberPullback (evalPlane 0) (evalPlane (Q 1 1)) (evalPlane S) γ) 0 ≠ 0 := by
  obtain ⟨γ, hγ, _, _, hres⟩ := marked_residue 1 1 t ht
  refine ⟨γ, hγ, fun h => ?_⟩
  have hi := congrArg Complex.im hres
  rw [h, mul_zero] at hi
  simp only [Complex.zero_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re] at hi
  norm_num at hi

example (a : ℝ) (ha : a = 0 ∨ a = 1) :
    ∃ γ : ℂ → Plane, γ 0 = z a ∧
      TauCeti.Contour.residue (fiberPullback (evalPlane 0) (evalPlane (Q 0 0)) (evalPlane S) γ) 0 = 0 := by
  have hJ : a ∈ J := by rcases ha with rfl | rfl <;> norm_num [J]
  obtain ⟨γ, hγ, _, _, hres⟩ := marked_residue 0 0 a hJ
  have hzero : ((0 + (a * (a - 1)) ^ 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 0 := by
    rcases ha with rfl | rfl <;> norm_num
  rw [hzero] at hres
  exact ⟨γ, hγ, (mul_eq_zero.mp hres).resolve_left Complex.I_ne_zero⟩

/-- Both compact endpoints have their full order on the actual analytic
single-plane chart. The complex chart, not just its real trace, is fixed. -/
private theorem endpoint_chart (c b a : ℝ) (ha : a = 0 ∨ a = 1) :
    ∃ G : PlaneEnergyChart S H (a : ℂ) (z a),
      analyticOrderAt (evalPlane (L c b) ∘ G.toFun) (a : ℂ) = 2 ∧
      (∀ᶠ t : ℂ in 𝓝 (a : ℂ), G.toFun t = (t, 0)) ∧
      ∀ᶠ t : ℝ in 𝓝 a, G.toFun t = z t := by
  have hJ : a ∈ J := by rcases ha with rfl | rfl <;> norm_num [J]
  obtain ⟨G, hG, hord, _⟩ := exists_diagonalLevel_at_energy (P := 0) (Q := Q c b) (μ := Complex.I)
    H_real isOpen_Ioo hJconn hz hu hupos hmark hreal (hM c b) hMne hJ
  refine ⟨G, hord.trans (order_at_endpoint a ha), ?_, hG⟩
  have hY : ContinuousAt (fun t : ℂ => (G.toFun t).2 + 1) (a : ℂ) :=
    G.analyticAt.continuousAt.snd.add continuousAt_const
  have hnear : ∀ᶠ t : ℂ in 𝓝 (a : ℂ), (G.toFun t).2 + 1 ≠ 0 :=
    hY.eventually_ne (by simp [G.at_center, z])
  filter_upwards [G.eventually_mark, hnear] with t ht hne
  have hy : (G.toFun t).2 * ((G.toFun t).2 + 1) = 0 :=
    (mul_eq_zero.mp (by simpa only [eval_S] using ht.1)).resolve_left Complex.I_ne_zero
  exact Prod.ext (by simpa only [eval_H] using ht.2) ((mul_eq_zero.mp hy).resolve_right hne)

/-- The unshifted zero is itself isolated in the full complex plane,
despite its order being two. -/
example (c b : ℝ) :
    PaperLib.AlgebraicGeometry.AffineSpace.IsIsolatedZero ℂ (planeShiftSystem S (L c b) 0)
      (planeAffineCoordinates (z 0)) := by
  obtain ⟨G, hord, _, _⟩ := endpoint_chart c b 0 (Or.inl rfl)
  have hzero : evalPlane (L c b) (z 0) = 0 := by
    simpa only [Function.comp_apply, G.at_center] using
      apply_eq_zero_of_analyticOrderAt_ne_zero (hord.trans_ne (by decide))
  have hfinite : analyticOrderAt (fun t => evalPlane (L c b) (G.toFun t) - evalPlane (L c b) (z 0)) 0 ≠ ⊤ := by
    simpa only [hzero, sub_zero, Function.comp_def, Complex.ofReal_zero] using hord.trans_ne (by decide : (2 : ℕ∞) ≠ ⊤)
  exact planeShift_isIsolatedZero (hmark 0 (by norm_num [J])).1 hzero
    (by simpa only [hzero] using G.eventually_eq_of_level (L c b) hfinite)

private theorem sum_endpoint_orders :
    (∑ t ∈ ({0, 1} : Finset ℝ), analyticOrderNatAt M t) = 4 := by
  classical
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  norm_num [analyticOrderNatAt, order_at_endpoint 0 (Or.inl rfl), order_at_endpoint 1 (Or.inr rfl)]

example : zeroOrderCount M (Set.Icc 0 1) = 4 := by
  classical
  let s : Finset ℝ := {0, 1}
  have hset : {t ∈ Set.Icc (0 : ℝ) 1 | M t = 0} = (s : Set ℝ) := by
    ext t
    constructor
    · rintro ⟨_, h⟩
      have hz : t = 0 ∨ t = 1 := by
        simpa [M, mul_eq_zero, sub_eq_zero] using h
      simpa [s] using hz
    · intro ht
      have hz : t = 0 ∨ t = 1 := by simpa [s] using ht
      rcases hz with rfl | rfl <;> norm_num [M]
  unfold zeroOrderCount
  rw [hset, finsum_mem_eq_finite_toFinset_sum _ s.finite_toSet, Finset.finite_toSet_toFinset]
  exact sum_endpoint_orders

/-- One common complex shift gives four distinct isolated solutions of
the two plane equations, accounting for both double endpoint zeros.
The test applies to the genuine and removable cases above. -/
example (c b : ℝ) : ∃ η : ℝ, 0 < η ∧ ∀ δ : ℂ, δ ≠ 0 → ‖δ‖ < η →
    ∃ T : Finset Plane, T.card = 4 ∧ ∀ w ∈ T, evalPlane S w = 0 ∧ evalPlane (L c b) w = δ ∧
      (∀ᶠ v in 𝓝 w, evalPlane S v = 0 → evalPlane (L c b) v = δ → v = w) ∧
      PaperLib.AlgebraicGeometry.AffineSpace.IsIsolatedZero ℂ (planeShiftSystem S (L c b) δ)
        (planeAffineCoordinates w) := by
  classical
  let s : Finset ℝ := {0, 1}
  have hs : ∀ t ∈ s, t ∈ J ∧ M t = 0 := by
    intro t ht
    have ha : t = 0 ∨ t = 1 := by simpa [s] using ht
    rcases ha with rfl | rfl <;> norm_num [J, M]
  have hsum : (∑ t ∈ s, analyticOrderNatAt M t) = 4 := sum_endpoint_orders
  obtain ⟨η, hη, hshift⟩ := exists_common_shift_real_marking (P := 0) (Q := Q c b) (μ := Complex.I)
    H_real isOpen_Ioo hJconn hz hu hupos hmark hreal (hM c b) hMne s hs
  refine ⟨η, hη, ?_⟩
  intro δ hδ hsmall
  obtain ⟨T, hcard, hT⟩ := hshift δ hδ hsmall
  refine ⟨T, hcard.trans hsum, ?_⟩
  intro w hw
  obtain ⟨hS, hL, hiso⟩ := hT w hw
  exact ⟨hS, hL, hiso, planeShift_isIsolatedZero hS hL hiso⟩

private theorem Q_degree (c b : ℝ) : (Q c b).totalDegree ≤ 4 := by
  have hx : (X 0 - 1 : PlanePolynomial).totalDegree ≤ 1 := by
    simpa using totalDegree_sub_C_le (X 0 : PlanePolynomial) 1
  have hm : (X 0 * (X 0 - 1) : PlanePolynomial).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by simpa using Nat.add_le_add_left hx 1)
  have hp : ((X 0 * (X 0 - 1) : PlanePolynomial) ^ 2).totalDegree ≤ 4 :=
    (totalDegree_pow _ _).trans (by omega)
  exact (totalDegree_add _ _).trans (max_le (by simp only [totalDegree_C]; omega) hp)

private theorem S_degree : S.totalDegree ≤ 2 := by
  have hsum : (X 1 + 1 : PlanePolynomial).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (by simp)
  have hmul : (X 1 * (X 1 + 1) : PlanePolynomial).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by simpa using Nat.add_le_add_left hsum 1)
  exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hmul)

/-- On the full closed interval, the sum is bounded by the paper's literal
degree expression, here at most 2*2*4=16, rather than the paired bound
derived by treating the coordinate blocks as independent. -/
example (c b : ℝ) : {t ∈ Set.Icc (0 : ℝ) 1 | M t = 0}.Finite ∧
    (∑ᶠ t ∈ {t ∈ Set.Icc (0 : ℝ) 1 | M t = 0}, analyticOrderNatAt M t) ≤ 16 := by
  obtain ⟨hfinite, hbound⟩ := real_marking_zeroOrder_sum_le_paper_diagonal
    (P := 0) (Q := Q c b) (μ := Complex.I) H_real isOpen_Ioo hJconn hz hu hupos hmark hreal
    (hM c b) hMne (Set.Icc 0 1) hI
  have hr : max (max (0 : PlanePolynomial).totalDegree (Q c b).totalDegree + H.totalDegree - 1)
      (S.totalDegree + H.totalDegree - 2) ≤ 4 := by
    simp only [H, totalDegree_X, totalDegree_zero, zero_max, Nat.add_sub_cancel]
    have hp := S_degree
    have hq := Q_degree c b
    omega
  exact ⟨hfinite, hbound.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 S_degree) hr)⟩

-- A component of the shifted system can be a whole line, even in two
-- variables. The Euclidean-to-minimal-prime step must not assume finiteness.
private def S' : PlanePolynomial := X 0 * (X 0 - 1)
private def L' : PlanePolynomial := X 0 * X 1 + 1
private def q' : Plane := (1, 0)

private theorem eval_S' (w : Plane) : evalPlane S' w = w.1 * (w.1 - 1) := by
  simp [S', evalPlane, coord0]

private theorem eval_L' (w : Plane) : evalPlane L' w = w.1 * w.2 + 1 := by
  simp [L', evalPlane, coord0, coord1]

example : PaperLib.AlgebraicGeometry.AffineSpace.IsIsolatedZero ℂ (planeShiftSystem S' L' 1)
      (planeAffineCoordinates q') ∧
    {w : Plane | evalPlane S' w = 0 ∧ evalPlane L' w = 1}.Infinite := by
  have hS : evalPlane S' q' = 0 := by simp [eval_S', q']
  have hL : evalPlane L' q' = 1 := by simp [eval_L', q']
  have hne : ∀ᶠ w : Plane in 𝓝 q', w.1 ≠ 0 :=
    continuous_fst.continuousAt.eventually_ne (by simp [q'])
  have hiso : ∀ᶠ w in 𝓝 q', evalPlane S' w = 0 → evalPlane L' w = 1 → w = q' := by
    filter_upwards [hne] with w hw hs hl
    rw [eval_S'] at hs
    rw [eval_L'] at hl
    have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hw)
    have h2 := (mul_eq_zero.mp (add_eq_right.mp hl)).resolve_left hw
    exact Prod.ext h1 h2
  refine ⟨planeShift_isIsolatedZero hS hL hiso, ?_⟩
  let line : ℂ → Plane := fun t => (0, t)
  have hinj : Function.Injective line := fun t u h => congrArg Prod.snd h
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨t, rfl⟩
  simp [line, eval_S', eval_L']

/-- A degree-zero level cannot give an isolated point in the two-equation
system. No separate positive level degree assumption entered the count. -/
example (S : PlanePolynomial) (δ : ℂ) (T : Finset Plane)
    (hT : ∀ w ∈ T, evalPlane S w = 0 ∧
      ∀ᶠ v in 𝓝 w, evalPlane S v = 0 → v = w) : T = ∅ := by
  have hcard := planeShift_card_le (S := S) (L := C δ) (δ := δ) (m := 0) (by simp) T
    (fun w hw => ⟨(hT w hw).1, by simp [evalPlane],
      ((hT w hw).2).mono (fun v hv hS _ => hv hS)⟩)
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using hcard))
