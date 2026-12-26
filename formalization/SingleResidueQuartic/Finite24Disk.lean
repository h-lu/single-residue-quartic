module

public import SingleResidueQuartic.Finite24Root
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact one-root Rouché certificates and complex-tube bounds

The zero count is with multiplicity and includes exclusion of boundary
zeros. In particular the sole enclosed denominator root cannot be a
multiple root, or a root appearing at the puncture Z=0.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Finite24

open SingleResidueQuartic.Lower
open Table Metric Set
open scoped Table Polynomial

theorem polynomial_rouche_one {P Q : Polynomial ℂ} {c a : ℂ} {r : ℝ}
    (ha : a ∈ ball c r) (ha0 : P.eval a=0) (ha1 : P.derivative.eval a ≠ 0)
    (honly : ∀ z ∈ ball c r, P.eval z=0 → z=a)
    (hsmall : ∀ z ∈ sphere c r, ‖P.eval z-Q.eval z‖ < ‖P.eval z‖) :
    ∃ z, z ∈ ball c r ∧ Q.eval z=0 ∧ Q.derivative.eval z ≠ 0 ∧
      ∀ v ∈ closedBall c r, Q.eval v=0 → v=z := by
  classical
  have hP : AnalyticOnNhd ℂ (fun z => P.eval z) (closedBall c r) :=
    fun z _ => AnalyticOnNhd.eval_polynomial P z (Set.mem_univ z)
  have hQ : AnalyticOnNhd ℂ (fun z => Q.eval z) (closedBall c r) :=
    fun z _ => AnalyticOnNhd.eval_polynomial Q z (Set.mem_univ z)
  have hord : analyticOrderAt (fun z => P.eval z) a = 1 :=
    (hP a (ball_subset_closedBall ha)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero ha0
      (by rw [(P.hasDerivAt a).deriv]; exact ha1)
  have hPcount := hP.zeroMultiset_eq_replicate ha (d := 1) (by simpa using hord)
    (fun z hz hn h0 => hn (honly z hz h0))
  have hboundary (z : ℂ) (hz : z ∈ sphere c r) : Q.eval z ≠ 0 := by
    intro h0
    simpa [h0] using hsmall z hz
  have hc := TauCeti.rouche hP hQ hsmall
  rw [← hP.card_zeroMultiset, ← hQ.card_zeroMultiset, hPcount, Multiset.card_replicate] at hc
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.mp hc.symm
  have hmem : z ∈ AnalyticOnNhd.zeroMultiset (fun v => Q.eval v) (ball c r) := by simp [hz]
  obtain ⟨hi,h0⟩ := (hQ.mem_zeroMultiset_iff hboundary).mp hmem
  have h1 := hQ.analyticOrderAt_eq_count_zeroMultiset hboundary (ball_subset_closedBall hi)
  rw [hz, Multiset.count_singleton_self] at h1
  have hder := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    (hQ z (ball_subset_closedBall hi)) (n := 1)).mp h1).2
  rw [iteratedDeriv_one, (Q.hasDerivAt z).deriv] at hder
  refine ⟨z,hi,h0,hder,?_⟩
  intro v hv hv0
  have hb : v ∈ ball c r := by
    apply mem_ball.mpr
    exact lt_of_le_of_ne (mem_closedBall.mp hv)
      (fun h => hboundary v (mem_sphere.mpr h) hv0)
  have hm := (hQ.mem_zeroMultiset_iff hboundary).mpr ⟨hb,hv0⟩
  simpa [hz] using hm

def hReal (u : ℝ) : ℝ := 1+(etaQ:ℝ)*(1/2+u)
def radiusReal (u : ℝ) : ℝ := Real.sqrt (hReal u)

private theorem eta_pos : 0 < (etaQ:ℝ) := by norm_num [etaQ]
private theorem eta_small : (etaQ:ℝ) < 1/1000 := by norm_num [etaQ]
private theorem R_pos : 0 < (R:ℝ) := by norm_num [R]
private theorem width_small : (widthQ:ℝ) < 1/2 := by norm_num [widthQ]

theorem radiusReal_bounds {u : ℝ} (hu : |u| ≤ (widthQ:ℝ)) :
    1 < radiusReal u ∧ radiusReal u < 9/8 ∧
      37/20 < (R:ℝ)*radiusReal u ∧ (R:ℝ)*radiusReal u < 19/10 := by
  have htu : 0 < 1/2+u ∧ 1/2+u < 1 := by
    have h := abs_le.mp hu
    constructor <;> linarith [h.1,h.2,width_small]
  have hlow : 1 < hReal u := by
    unfold hReal
    linarith [mul_pos eta_pos htu.1]
  have hhigh : hReal u < 1+1/1000 := by
    unfold hReal
    linarith [mul_lt_mul_of_pos_left htu.2 eta_pos, eta_small]
  have hr0 := Real.sqrt_nonneg (hReal u)
  have hrs : radiusReal u^2 = hReal u := Real.sq_sqrt (by linarith)
  have hr1 : 1 < radiusReal u := by
    by_contra! hn
    have hh := pow_le_pow_left₀ (show 0≤radiusReal u from hr0) hn 2
    rw [one_pow] at hh
    linarith
  have hr2 : radiusReal u < 76/75 := by
    by_contra! hn
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤76/75) hn 2
    nlinarith
  constructor
  · exact hr1
  · refine ⟨by linarith,?_,?_⟩ <;> norm_num [R] <;> linarith

theorem midpoint_norm_at_zero (u : ℂ) : (1:ℝ) < ‖eval toComplex 0 u Bmid‖ := by
  have h := midpoint_center_re
  have he : toComplex (evalQ Bmid 0 0) = eval toComplex 0 0 Bmid := by
    simpa using map_evalQ Bmid 0 0
  have he' : eval toComplex 0 u Bmid = eval toComplex 0 0 Bmid := by rw [Bmid_formula, Bmid_formula]
  rw [he', ← he]
  have hr := Complex.abs_re_le_norm (toComplex (evalQ Bmid 0 0))
  have hh := (neg_le_abs (toComplex (evalQ Bmid 0 0)).re).trans hr
  rw [toComplex_re] at hh
  have h' : ((evalQ Bmid 0 0).re : ℝ) < -1 := by exact_mod_cast h
  linarith

theorem Bf_center_ne_zero {u : ℂ} (hu : ‖u‖ ≤ (widthQ:ℝ)) :
    eval toComplex 0 u Bf ≠ 0 := by
  have h := real_bracket_norm_bound (z := 0) (by norm_num) hu
  have hb := midpoint_norm_at_zero u
  intro hz
  rw [hz, zero_sub, norm_neg] at h
  linarith

/-- The actual finite-η denominator has one simple root on the physical
disk, no other root on its closure, and no root at the center. -/
theorem one_enclosed_root {u : ℝ} (hu : |u| ≤ (widthQ:ℝ)) :
    ∃ z : ℂ, ‖z‖ < radiusReal u ∧ z ≠ 0 ∧
      (atInput Bf (u:ℂ)).eval z=0 ∧ (atInput Bf (u:ℂ)).derivative.eval z ≠ 0 ∧
      ∀ v : ℂ, ‖v‖ ≤ radiusReal u → (atInput Bf (u:ℂ)).eval v=0 → v=z := by
  obtain ⟨h1,h2,h3,h4⟩ := radiusReal_bounds hu
  have hu' : ‖(u:ℂ)‖ ≤ (widthQ:ℝ) := by simpa using hu
  have hz0 : (atInput Bmid (u:ℂ)).eval zMid=0 := by
    rw [eval_atInput, Bmid_factor, w_mid, sub_self, neg_zero, zero_mul, zero_mul, zero_mul]
  have hz1 : (atInput Bmid (u:ℂ)).derivative.eval zMid ≠ 0 := by
    rw [derivative_atInput, eval_atInput]
    have h : eval toComplex zMid (u:ℂ) (dx Bmid) =
        eval toComplex zMid 0 (dx Bmid) := by
      have hf : atInput Bmid (u:ℂ) = atInput Bmid 0 := by
        apply Polynomial.funext
        intro z
        rw [eval_atInput, eval_atInput, Bmid_formula, Bmid_formula]
      have hfd := congrArg Polynomial.derivative hf
      rw [derivative_atInput, derivative_atInput] at hfd
      simpa only [eval_atInput] using congrArg (Polynomial.eval zMid) hfd
    have hmap : toComplex (evalQ (dx Bmid) zMidQ 0) = eval toComplex zMid 0 (dx Bmid) := by
      simpa [zMid] using map_evalQ (dx Bmid) zMidQ 0
    rw [h, ← hmap]
    exact fun h0 => midpoint_derivative_nonzero (toComplex_injective (h0.trans (map_zero _).symm))
  have hs : ∀ z ∈ sphere (0:ℂ) (radiusReal u),
      ‖(atInput Bmid (u:ℂ)).eval z-(atInput Bf (u:ℂ)).eval z‖ <
        ‖(atInput Bmid (u:ℂ)).eval z‖ := by
    intro z hz
    rw [mem_sphere, dist_zero_right] at hz
    rw [eval_atInput, eval_atInput, norm_sub_rev]
    have he := real_bracket_norm_bound (z := z) (by rw [hz]; exact h2.le) hu'
    exact he.trans (midpoint_separation (by rwa [hz]) (by rwa [hz]))
  obtain ⟨z,hz,h0,hd,huniq⟩ := polynomial_rouche_one
    (P := atInput Bmid (u:ℂ)) (Q := atInput Bf (u:ℂ))
    (c := 0) (r := radiusReal u) (a := zMid)
    (by rw [mem_ball, dist_zero_right, norm_zMid]; linarith) hz0 hz1
    (fun v hv he => midpoint_unique
      (show (R:ℝ)*‖v‖ < 19/10 from (mul_lt_mul_of_pos_left
        (by simpa only [mem_ball,dist_zero_right] using hv) R_pos).trans h4)
      (by simpa only [eval_atInput] using he)) hs
  refine ⟨z,by simpa only [mem_ball,dist_zero_right] using hz,?_,h0,hd,?_⟩
  · intro hz'
    subst z
    exact Bf_center_ne_zero hu' (by simpa only [eval_atInput] using h0)
  · intro v hv hv0
    exact huniq v (by simpa only [mem_closedBall,dist_zero_right] using hv) hv0

/-- Norm estimates used on the complex transverse tube, before any ODE
or Cauchy estimate. The norm-square hypothesis is satisfied by
Z=√h exp(iθ) for the holomorphic square root and real angles. -/
theorem tube_radial_bounds {z u : ℂ} (hu : ‖u‖ ≤ (tubeQ:ℝ))
    (h : ‖z‖^2 = ‖energy u‖) :
    7/8 < ‖z‖ ∧ ‖z‖ < 9/8 ∧
      37/20 < (R:ℝ)*‖z‖ ∧ (R:ℝ)*‖z‖ < 19/10 := by
  have hcap : ‖energy u-1‖ < (etaQ:ℝ) := by
    rw [energy, add_sub_cancel_left, norm_mul]
    have he : ‖(etaQ:ℂ)‖ = (etaQ:ℝ) := by
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos eta_pos]
    rw [he]
    have hh := norm_add_le (1/2:ℂ) u
    have hnorm : ‖(1/2:ℂ)‖ = (1/2:ℝ) := by rw [norm_div]; norm_num
    rw [hnorm] at hh
    have hr : (tubeQ:ℝ)<1/2 := by norm_num [tubeQ]
    exact mul_lt_of_lt_one_right eta_pos (by linarith)
  have hlo : 1-(etaQ:ℝ) < ‖energy u‖ := by
    -- Use the reverse triangle inequality, rather than any argument of h.
    have ht' := norm_le_insert' (1:ℂ) (energy u)
    rw [norm_one, norm_sub_rev] at ht'
    linarith
  have hhi : ‖energy u‖ < 1+(etaQ:ℝ) := by
    have hh := norm_le_insert' (energy u) (1:ℂ)
    rw [norm_one] at hh
    linarith
  have hrlo : (74/75:ℝ) < ‖z‖ := by
    by_contra! hn
    have hh := pow_le_pow_left₀ (norm_nonneg z) hn 2
    nlinarith [eta_small]
  have hrhi : ‖z‖ < (76/75:ℝ) := by
    by_contra! hn
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤76/75) hn 2
    nlinarith [eta_small]
  refine ⟨by linarith,by linarith,?_,?_⟩ <;> norm_num [R] <;> linarith

theorem physical_tube_coefficient_bounds {z u : ℂ} (hu : ‖u‖ ≤ (tubeQ:ℝ))
    (h : ‖z‖^2 = ‖energy u‖) :
    (1/2^20:ℝ) < ‖evalPlane S (point (energy u) z)‖ ∧
      ‖evalPlane S (point (energy u) z)‖ < 2^40 ∧
      ‖evalPlane T (point (energy u) z)‖ < 2^40 := by
  obtain ⟨hlo,hhi,hsep1,hsep2⟩ := tube_radial_bounds hu h
  have hz : z ≠ 0 := by
    intro hz
    norm_num [hz] at hlo
  have hm := midpoint_separation (z := z) (u := u) hsep1 hsep2
  have hb (p : Table) : ‖eval toComplex z u p‖ ≤ (majorant p (9/8) tubeQ:ℝ) :=
    norm_eval_le_majorant p (by norm_num) (by norm_num [tubeQ]) (by simpa using hhi.le) hu
  have hd := hb Bdiff
  rw [Bdiff, eval_sub] at hd
  change ‖eval toComplex z u Bf-eval toComplex z u Bmid‖ ≤
    (majorant Bdiff (9/8) tubeQ:ℝ) at hd
  have hδ : (1/2^20:ℝ) * (9/8)^6 < 1/10000-(majorant Bdiff (9/8) tubeQ:ℝ) := by
    have hh : (1/10000-(majorant Bdiff (9/8) tubeQ:ℝ))/(9/8)^6 > (1/2^20:ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using
        (Rat.cast_lt (K := ℝ)).mpr tube_lower_coefficient_bound
    exact (lt_div_iff₀ (by norm_num)).mp hh
  have hnorm : (1/2^20:ℝ) * (9/8)^6 < ‖eval toComplex z u Bf‖ := by
    have ht := norm_le_insert' (eval toComplex z u Bmid) (eval toComplex z u Bf)
    rw [norm_sub_rev] at ht
    linarith
  have hboundB : (majorant Bf (9/8) tubeQ:ℝ) < (2^40:ℝ)*(7/8)^6 := by
    have hh : (majorant Bf (9/8) tubeQ:ℝ)/(7/8)^6 < (2^40:ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).mpr tube_B_coefficient_bound
    exact (div_lt_iff₀ (by norm_num)).mp hh
  have hboundA : (majorant Af (9/8) tubeQ:ℝ) < (2^40:ℝ)*(7/8)^6 := by
    have hh : (majorant Af (9/8) tubeQ:ℝ)/(7/8)^6 < (2^40:ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).mpr tube_A_coefficient_bound
    exact (div_lt_iff₀ (by norm_num)).mp hh
  have hB := hb Bf
  have hA := hb Af
  rw [Bf_exact u hz, norm_mul, norm_pow] at hB hnorm
  rw [Af_exact u hz, norm_mul, norm_pow] at hA
  have hpower1 := pow_le_pow_left₀ (norm_nonneg z) hhi.le 6
  have hpower2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤7/8) hlo.le 6
  constructor
  · by_contra! hin
    have ht := mul_le_mul hpower1 hin (norm_nonneg _) (by norm_num)
    nlinarith
  · constructor
    · by_contra! hin
      have ht := mul_le_mul hpower2 hin (by norm_num) (by norm_num)
      nlinarith
    · by_contra! hin
      have ht := mul_le_mul hpower2 hin (by norm_num) (by norm_num)
      nlinarith

end SingleResidueQuartic.Finite24
