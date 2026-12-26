module

public import SingleResidueQuartic.PlaneCounting
public import SingleResidueQuartic.ReturnBound
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

/-! The separate real-marking bound in §2. On the real representation interval
the mark is fixed by conjugation. The level on the single complex energy
chart is the actual diagonal of the paired level, so its finite vanishing
orders are the real first variation's orders. No nonvanishing-residue
hypothesis or global proper-intersection hypothesis is required. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Filter MvPolynomial
open scoped Topology

/-- The plane level polynomial in the diagonal paragraph of §2, using
the normalized numerator. The variables of the two factors are identified,
not conjugated. -/
def diagonalLevel (U V : PlanePolynomial) (c : ℝ) : PlanePolynomial :=
  U * conjugatePolynomial V + V * conjugatePolynomial U -
    C (2 * (c : ℂ)) * (V * conjugatePolynomial V)

theorem diagonalLevel_eq_rename (U V : PlanePolynomial) (c : ℝ) :
    diagonalLevel U V c = rename (Sum.elim id id) (pairedLevel U V c) := by
  have hl : (Sum.elim id id : Fin 2 ⊕ Fin 2 → Fin 2) ∘ Sum.inl = id := rfl
  have hr : (Sum.elim id id : Fin 2 ⊕ Fin 2 → Fin 2) ∘ Sum.inr = id := rfl
  simp only [diagonalLevel, pairedLevel, map_sub, map_add, map_mul, rename_C,
    rename_rename, hl, hr, rename_id_apply]

theorem eval_diagonalLevel (U V : PlanePolynomial) (c : ℝ) (q : Plane) :
    evalPlane (diagonalLevel U V c) q = evalPaired (pairedLevel U V c) (q, q) := by
  rw [eval_pairedLevel]
  simp only [diagonalLevel, evalPlane, eval_sub, eval_add, eval_mul, eval_C]

/-- Identifying the coordinate blocks does not increase the total degree,
even though the variable map is not injective. -/
theorem diagonalLevel_degree_le {U V : PlanePolynomial} (c : ℝ) {r : ℕ}
    (hU : U.totalDegree ≤ r) (hV : V.totalDegree ≤ r) : (diagonalLevel U V c).totalDegree ≤ 2 * r := by
  rw [diagonalLevel_eq_rename]
  exact (totalDegree_rename_le _ _).trans (pairedLevel_degree_le c hU hV)

/-- At a real point the clearing factor is nonzero whenever the residue
determinant is nonzero. There is no requirement that the polynomial S
have real coefficients. -/
theorem diagonalLevelFactor_ne_zero_of_real {V : PlanePolynomial} {q : Plane}
    (hq : star q = q) (hV : evalPlane V q ≠ 0) :
    2 * evalPlane V q * evalPlane (conjugatePolynomial V) q ≠ 0 := by
  have hv' : evalPlane (conjugatePolynomial V) q = star (evalPlane V q) := by
    simpa only [hq] using eval_conjugatePolynomial V q
  rw [hv']
  exact mul_ne_zero (mul_ne_zero _root_.two_ne_zero hV) (star_ne_zero.mpr hV)

/-- On the real mark the diagonal polynomial equals the same normalized
displacement times the same unit as in the paired representation. -/
theorem diagonalLevel_eq_displacement_div (U V : PlanePolynomial) (c : ℝ) (q : Plane) {u M : ℝ}
    (hq : star q = q) (hV : evalPlane V q ≠ 0) (hu : u ≠ 0)
    (hM : M = u * realResidueLevel U V c q) :
    evalPlane (diagonalLevel U V c) q =
      2 * evalPlane V q * evalPlane (conjugatePolynomial V) q * ((M / u : ℝ) : ℂ) := by
  rw [eval_diagonalLevel]
  simpa only [hq, pairedLevelFactor] using pairedLevel_eq_displacement_div U V c q hV hu hM

/-- For a mark in the real plane, the paired chart really is the diagonal
of the single-plane chart as a *complex analytic germ*. Agreement of the
two parametrizations on the real axis implies agreement of their holomorphic
extensions, by the order-preserving real restriction. -/
theorem PlaneEnergyChart.eventually_eq_paired_diagonal {S H : PlanePolynomial} {a : ℝ} {z : ℝ → Plane}
    (G : PlaneEnergyChart S H (a : ℂ) (z a))
    (B : PairedEnergyChart S H (a : ℂ) (z a, star (z a)))
    (hG : ∀ᶠ t : ℝ in 𝓝 a, G.toFun t = z t)
    (hB : ∀ᶠ t : ℝ in 𝓝 a, B.toFun t = (z t, star (z t)))
    (hreal : ∀ᶠ t : ℝ in 𝓝 a, star (z t) = z t) :
    (fun t => (G.toFun t, G.toFun t)) =ᶠ[𝓝 (a : ℂ)] B.toFun := by
  let F : ℂ → PairedPlane := fun t => (G.toFun t, G.toFun t) - B.toFun t
  have hF : AnalyticAt ℂ F (a : ℂ) := (G.analyticAt.prod G.analyticAt).fun_sub B.analyticAt
  have hR : ∀ᶠ t : ℝ in 𝓝 a, F t = 0 := by
    filter_upwards [hG, hB, hreal] with t ht ht' hz
    simp only [F, ht, ht', hz, sub_self]
  have hord : analyticOrderAt F (a : ℂ) = ⊤ := by
    rw [← hF.analyticOrderAt_comp_ofReal, analyticOrderAt_eq_top]
    exact hR
  filter_upwards [analyticOrderAt_eq_top.mp hord] with t ht
  exact sub_eq_zero.mp ht

section RealCounting

variable {P Q S H : PlanePolynomial} {μ : ℂ} {c : ℝ}
  {z : ℝ → Plane} {u M : ℝ → ℝ} {J : Set ℝ}
  (hH : conjugatePolynomial H = H) (hJ : IsOpen J) (hJconn : IsPreconnected J)
  (hz : AnalyticOnNhd ℝ z J) (hu : AnalyticOnNhd ℝ u J) (hupos : ∀ t ∈ J, 0 < u t)
  (hmark : ∀ t : ℝ, t ∈ J → evalPlane S (z t) = 0 ∧ evalPlane H (z t) = (t : ℂ) ∧
    evalPlane (polynomialDenominator S H) (z t) ≠ 0)
  (hreal : ∀ t ∈ J, star (z t) = z t)
  (hM : Set.EqOn M (fun t => u t *
    realResidueLevel (normalizedNumerator μ P Q H) (polynomialDenominator S H) c (z t)) J)
  (hMne : ∃ t ∈ J, M t ≠ 0)

include hH hJ hJconn hz hu hupos hmark hreal hM hMne

/-- The actual real-marking chart at any energy in the open representation
interval. The equality of finite orders uses the already proved paired
order theorem; the chart and its uniqueness are in the *single* plane. -/
theorem exists_diagonalLevel_at_energy {a : ℝ} (ha : a ∈ J) :
    ∃ G : PlaneEnergyChart S H (a : ℂ) (z a),
      (∀ᶠ t : ℝ in 𝓝 a, G.toFun t = z t) ∧
      analyticOrderAt (evalPlane (diagonalLevel (normalizedNumerator μ P Q H)
        (polynomialDenominator S H) c) ∘ G.toFun) (a : ℂ) = analyticOrderAt M a ∧
      analyticOrderAt M a ≠ ⊤ := by
  have hnear : ∀ᶠ t : ℝ in 𝓝 a, t ∈ J := hJ.mem_nhds ha
  obtain ⟨G, hG⟩ := exists_real_planeEnergyChart (hz a ha).continuousAt
    (hnear.mono (fun t ht => ⟨(hmark t ht).1, (hmark t ht).2.1⟩)) (hmark a ha).2.2
  obtain ⟨B, hB, hord, hfinite⟩ :=
    exists_pairedLevel_at_energy hH hJ hJconn ha hz hu hupos hmark hM hMne
  have hdiag := G.eventually_eq_paired_diagonal B hG hB (hnear.mono hreal)
  have hlevel : (evalPlane (diagonalLevel (normalizedNumerator μ P Q H)
        (polynomialDenominator S H) c) ∘ G.toFun) =ᶠ[𝓝 (a : ℂ)]
      (evalPaired (pairedLevel (normalizedNumerator μ P Q H)
        (polynomialDenominator S H) c) ∘ B.toFun) := by
    filter_upwards [hdiag] with t ht
    simp only [Function.comp_apply, eval_diagonalLevel, ht]
  exact ⟨G, hG, (analyticOrderAt_congr hlevel).trans hord, hfinite⟩

/-- The formal isolated-point hypothesis is derived from the real-marking
data: one common small nonzero complex shift realizes exactly the selected
real multiplicity sum as a finite collection of isolated points of the two
plane equations. The full shifted zero locus need not be finite. -/
theorem exists_common_shift_real_marking (s : Finset ℝ)
    (hs : ∀ t ∈ s, t ∈ J ∧ M t = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℂ, δ ≠ 0 → ‖δ‖ < ε → ∃ T : Finset Plane,
      T.card = ∑ t ∈ s, analyticOrderNatAt M t ∧
      ∀ w ∈ T, evalPlane S w = 0 ∧
        evalPlane (diagonalLevel (normalizedNumerator μ P Q H) (polynomialDenominator S H) c) w = δ ∧
        ∀ᶠ v in 𝓝 w, evalPlane S v = 0 →
          evalPlane (diagonalLevel (normalizedNumerator μ P Q H) (polynomialDenominator S H) c) v = δ →
          v = w := by
  let U := normalizedNumerator μ P Q H
  let V := polynomialDenominator S H
  let L := diagonalLevel U V c
  choose G hG hord hfinite using fun i : s =>
    exists_diagonalLevel_at_energy hH hJ hJconn hz hu hupos hmark hreal hM hMne (hs i i.property).1
  have hzero (i : s) : evalPlane L (z i) = 0 := by
    have hi := hs i i.property
    have heq := diagonalLevel_eq_displacement_div U V c (z i)
      (hreal i hi.1) (hmark i hi.1).2.2 (hupos i hi.1).ne' (hM hi.1)
    simpa [L, hi.2] using heq
  have hinj : Function.Injective (fun i : s => ((i : ℝ) : ℂ)) :=
    Complex.ofReal_injective.comp Subtype.val_injective
  obtain ⟨ε, hε, hshift⟩ := exists_common_shift_isolated_plane_points hinj G L hzero
    (fun i => (hord i).trans_ne (hfinite i))
  have hsum : (∑ i : s, analyticOrderNatAt (evalPlane L ∘ (G i).toFun) ((i : ℝ) : ℂ)) =
      ∑ t ∈ s, analyticOrderNatAt M t := by
    calc
      _ = ∑ i : s, analyticOrderNatAt M (i : ℝ) :=
        Finset.sum_congr rfl (fun i _ => congrArg ENat.toNat (hord i))
      _ = _ := Finset.sum_coe_sort s _
  refine ⟨ε, hε, fun δ hδ hsmall => ?_⟩
  obtain ⟨T, hcard, hT⟩ := hshift δ hδ hsmall
  exact ⟨T, hcard.trans hsum, hT⟩

/-- The exact `2pr` bound for any finite selection of real zeros with real
marks. Only these marks, not the coefficients of S, P or Q, must be real. -/
theorem sum_real_marking_order_le_residue_degree_product (s : Finset ℝ)
    (hs : ∀ t ∈ s, t ∈ J ∧ M t = 0) :
    (∑ t ∈ s, analyticOrderNatAt M t) ≤ 2 * S.totalDegree * residueDegreeBudget P Q S H := by
  let U := normalizedNumerator μ P Q H
  let V := polynomialDenominator S H
  let L := diagonalLevel U V c
  let r := residueDegreeBudget P Q S H
  obtain ⟨hU, hV⟩ := polynomial_residue_degree_bounds P Q S H
  have hL : L.totalDegree ≤ 2 * r := diagonalLevel_degree_le c
    ((normalizedNumerator_degree_le μ P Q H).trans (hU.trans (le_max_left _ _)))
    (hV.trans (le_max_right _ _))
  obtain ⟨ε, hε, hshift⟩ :=
    exists_common_shift_real_marking hH hJ hJconn hz hu hupos hmark hreal hM hMne s hs
  let δ : ℂ := (ε / 2 : ℝ)
  have hδ : δ ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hε).ne'
  have hδsmall : ‖δ‖ < ε := by
    simpa only [δ, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le] using half_lt_self hε
  obtain ⟨T, hcard, hT⟩ := hshift δ hδ hδsmall
  rw [← hcard]
  exact (planeShift_card_le hL T hT).trans_eq (by dsimp [r]; ac_rfl)

/-- The whole zero set, or any subset of the representation interval, has
total order at most `2pr`. In particular a closed subinterval includes both
endpoints; the order at either endpoint is the order on the open interval. -/
theorem real_marking_zeroOrder_sum_le_residue_degree_product (K : Set ℝ) (hK : K ⊆ J) :
    {t ∈ K | M t = 0}.Finite ∧
      (∑ᶠ t ∈ {t ∈ K | M t = 0}, analyticOrderNatAt M t) ≤
        2 * S.totalDegree * residueDegreeBudget P Q S H := by
  obtain ⟨hfinite, _⟩ :=
    real_zeroOrder_sum_le_residue_degree_product hH hJ hJconn hz hu hupos hmark hM hMne K hK
  refine ⟨hfinite, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfinite]
  exact sum_real_marking_order_le_residue_degree_product hH hJ hJconn hz hu hupos hmark hreal hM hMne
    hfinite.toFinset (fun t ht => ⟨hK (hfinite.mem_toFinset.mp ht).1, (hfinite.mem_toFinset.mp ht).2⟩)

/-- The same bound written with the literal degree expression in the paper;
transversality proves the positivity needed for the natural subtractions. -/
theorem real_marking_zeroOrder_sum_le_paper_diagonal (K : Set ℝ) (hK : K ⊆ J) :
    {t ∈ K | M t = 0}.Finite ∧
      (∑ᶠ t ∈ {t ∈ K | M t = 0}, analyticOrderNatAt M t) ≤
        2 * S.totalDegree * max (max P.totalDegree Q.totalDegree + H.totalDegree - 1)
          (S.totalDegree + H.totalDegree - 2) := by
  have hdeg : 0 < S.totalDegree ∧ 0 < H.totalDegree := by
    obtain ⟨a, ha, _⟩ := hMne
    exact totalDegree_pos_of_transverse (hmark a ha).2.2
  obtain ⟨hp, hk⟩ := hdeg
  simpa only [residueDegreeBudget_eq_paper P Q S H hp hk] using
    real_marking_zeroOrder_sum_le_residue_degree_product hH hJ hJconn hz hu hupos hmark hreal hM hMne K hK

end RealCounting

/-- The physical degree consequences are quadratic rather than quartic. -/
theorem residue_diagonal_degree_product_le_four_square {P Q S H : PlanePolynomial} {D : ℕ}
    (hP : P.totalDegree ≤ D) (hQ : Q.totalDegree ≤ D) (hS : S.totalDegree ≤ D)
    (hH : H.totalDegree ≤ D + 1) :
    2 * S.totalDegree * residueDegreeBudget P Q S H ≤ 4 * D ^ 2 := by
  have hk : H.totalDegree - 1 ≤ D := by omega
  have hr : residueDegreeBudget P Q S H ≤ 2 * D := by
    unfold residueDegreeBudget
    have hPQ := max_le hP hQ
    have hp : S.totalDegree - 1 ≤ D := (Nat.sub_le ..).trans hS
    omega
  calc
    _ ≤ 2 * D * (2 * D) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS) hr
    _ = _ := by ring

namespace ResidueReturnFamily

variable {D : ℕ} (F : ResidueReturnFamily D)

/-- The real-marking subclass of the existing return data: both complex
coordinates of the mark are real throughout the representation interval. -/
def RealMarking : Prop := ∀ h ∈ F.J, star (F.z h) = F.z h

/-- Apply the diagonal bound to the actual first variation of the same
polynomial return family. This covers both genuine and relaxed data. -/
theorem zeroOrders_le_diagonal_bound (hreal : F.RealMarking) :
    {h ∈ F.interval | F.variation h = 0}.Finite ∧
      zeroOrderCount F.variation F.interval ≤ 2 * F.S.totalDegree * residueDegreeBudget F.P F.Q F.S F.H :=
  real_marking_zeroOrder_sum_le_residue_degree_product F.H_real F.J_open F.J_connected
    F.z_analytic F.u_analytic F.u_pos F.mark hreal F.representation F.variation_ne_zero
    F.interval F.interval_subset

theorem zeroOrders_le_four_square_bound (hreal : F.RealMarking) :
    {h ∈ F.interval | F.variation h = 0}.Finite ∧ zeroOrderCount F.variation F.interval ≤ 4 * D ^ 2 := by
  obtain ⟨hfinite, hbound⟩ := F.zeroOrders_le_diagonal_bound hreal
  exact ⟨hfinite, hbound.trans (residue_diagonal_degree_product_le_four_square
    F.P_degree F.Q_degree F.S_degree F.H_degree)⟩

/-- The previously established actual-return comparison inherits the
sharper bound on the real-marking subclass. -/
theorem fixedPointLimsup_le_diagonal_bound (hreal : F.RealMarking) :
    fixedPointLimsup F.ret F.interval ≤
      ((2 * F.S.totalDegree * residueDegreeBudget F.P F.Q F.S F.H : ℕ) : ℕ∞) :=
  F.fixedPointLimsup_le_variation.trans (Nat.cast_le.mpr (F.zeroOrders_le_diagonal_bound hreal).2)

end ResidueReturnFamily

end SingleResidueQuartic
