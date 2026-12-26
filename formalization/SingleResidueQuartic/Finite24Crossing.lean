module

public import SingleResidueQuartic.Finite24Readout
public import SingleResidueQuartic.Finite24BallData
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Certified residue crossing on the fixed finite-η bracket

This module concludes the algebraic/complex-pole part of §6. It does not
identify a fixed point of a perturbed Poincaré map. At a later stage the
normalized angular displacement must be constructed at ε=2⁻⁷⁵⁰ and
compared to this certified residue and derivative.
-/

@[expose] public noncomputable section
namespace SingleResidueQuartic.Finite24

open SingleResidueQuartic.Lower
open ComplexBall
open Table Set
open scoped Polynomial Topology

private theorem middle_input {u : ℝ} (hu : |u|≤(widthQ:ℝ)) :
    ‖(u:ℂ)-toComplex middleWindow.input‖ ≤ (middleWindow.width:ℝ) := by
  simpa [middleWindow] using hu

theorem marked_on_bracket {u : ℝ} (hu : |u|≤(widthQ:ℝ)) :
    DiskMark (atInput Af (u:ℂ)) (atInput Bf (u:ℂ)) (markRoot (u:ℂ)) ∧
      ‖markRoot (u:ℂ)-toComplex middleWindow.center‖ < (middleWindow.radius:ℝ) ∧
      ‖markRoot (u:ℂ)‖ < radiusReal u ∧
      (∀ v : ℂ, ‖v‖≤radiusReal u → (atInput Bf (u:ℂ)).eval v=0 → v=markRoot (u:ℂ)) := by
  obtain ⟨z,hz,hi,hc,h0,hd,_⟩ := middleWindow.exists_root middleWindow_certified (middle_input hu)
  have hr := (radiusReal_bounds hu).1
  obtain ⟨w,_,_,_,_,huniq⟩ := one_enclosed_root hu
  have eq := huniq z (hi.trans hr).le h0
  have hA := middleWindow.bounds_sound middleA_bound hz.le (middle_input hu)
  have hAn : (atInput Af (u:ℂ)).eval z ≠ 0 := by
    rw [eval_atInput]
    exact point_ne_zero hA middleA_apart
  have hm : DiskMark (atInput Af (u:ℂ)) (atInput Bf (u:ℂ)) z :=
    ⟨hi,hc,h0,hd,hAn,fun v hv hv0 => (huniq v (hv.trans hr.le) hv0).trans eq.symm⟩
  have he : markRoot (u:ℂ) = z := diskRoot_eq hm
  rw [he]
  exact ⟨hm,hz,hi.trans hr,fun v hv hv0 => (huniq v hv hv0).trans eq.symm⟩

private theorem width_nonneg : 0≤(widthQ:ℝ) := by norm_num [widthQ]

theorem left_root_enclosure :
    ‖markRoot ((-(widthQ:ℝ):ℝ):ℂ)-toComplex leftWindow.center‖ < (leftWindow.radius:ℝ) := by
  have hu : |-(widthQ:ℝ)|≤(widthQ:ℝ) := by rw [abs_neg,abs_of_nonneg width_nonneg]
  have hin : ‖((-(widthQ:ℝ):ℝ):ℂ)-toComplex leftWindow.input‖≤(leftWindow.width:ℝ) := by
    simp [leftWindow, Complex.ofReal_ratCast]
  obtain ⟨z,hz,hi,_,h0,_,_⟩ := leftWindow.exists_root leftWindow_certified hin
  have he := (marked_on_bracket hu).1.unique z hi.le h0
  simpa only [he] using hz

theorem right_root_enclosure :
    ‖markRoot ((widthQ:ℝ):ℂ)-toComplex rightWindow.center‖ < (rightWindow.radius:ℝ) := by
  have hu : |(widthQ:ℝ)|≤(widthQ:ℝ) := by rw [abs_of_nonneg width_nonneg]
  have hin : ‖((widthQ:ℝ):ℂ)-toComplex rightWindow.input‖≤(rightWindow.width:ℝ) := by
    simp [rightWindow, Complex.ofReal_ratCast]
  obtain ⟨z,hz,hi,_,h0,_,_⟩ := rightWindow.exists_root rightWindow_certified hin
  have he := (marked_on_bracket hu).1.unique z hi.le h0
  simpa only [he] using hz

theorem residue_left_sign : (1/2^86:ℝ) < (Rf ((-(widthQ:ℝ):ℝ):ℂ)).re := by
  have hin : ‖((-(widthQ:ℝ):ℝ):ℂ)-toComplex leftWindow.input‖≤(leftWindow.width:ℝ) := by
    simp [leftWindow, Complex.ofReal_ratCast]
  have ha := leftWindow.bounds_sound leftA_bound left_root_enclosure.le hin
  have hb := leftWindow.bounds_sound leftBz_bound left_root_enclosure.le hin
  have h := real_bounds (div_contains ha hb leftBz_apart)
  have h' : (1/2^86:ℝ) < (leftResidueBall.realLower:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_lt (K:=ℝ)).mpr leftResidueBall_positive
  exact h'.trans_le h.1

theorem residue_right_sign : (Rf ((widthQ:ℝ):ℂ)).re < -(1/2^86:ℝ) := by
  have hin : ‖((widthQ:ℝ):ℂ)-toComplex rightWindow.input‖≤(rightWindow.width:ℝ) := by
    simp [rightWindow, Complex.ofReal_ratCast]
  have ha := rightWindow.bounds_sound rightA_bound right_root_enclosure.le hin
  have hb := rightWindow.bounds_sound rightBz_bound right_root_enclosure.le hin
  have h := real_bounds (div_contains ha hb rightBz_apart)
  have h' : (rightResidueBall.realUpper:ℝ) < -(1/2^86:ℝ) := by
    simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_lt (K:=ℝ)).mpr rightResidueBall_negative
  exact h.2.trans_lt h'

theorem residue_rate_ball {u : ℝ} (hu : |u|≤(widthQ:ℝ)) :
    middleResidueRateBall.Contains (RfRate (u:ℂ)) := by
  have hz := (marked_on_bracket hu).2.1.le
  have hi := middle_input hu
  have hA := middleWindow.bounds_sound middleA_bound hz hi
  have hB := middleWindow.bounds_sound middleBz_bound hz hi
  have hAu := middleWindow.bounds_sound middleAu_bound hz hi
  have hAz := middleWindow.bounds_sound middleAz_bound hz hi
  have hBu := middleWindow.bounds_sound middleBu_bound hz hi
  have hBzu := middleWindow.bounds_sound middleBzu_bound hz hi
  have hBzz := middleWindow.bounds_sound middleBzz_bound hz hi
  have hPole := div_contains (neg_contains hBu) hB middleBz_apart
  have hR := div_contains hA hB middleBz_apart
  have hNumRate := add_contains hAu (mul_contains hAz hPole)
  have hDenRate := add_contains hBzu (mul_contains hBzz hPole)
  exact div_contains (sub_contains hNumRate (mul_contains hR hDenRate)) hB middleBz_apart

theorem residue_rate_bounds {u : ℝ} (hu : |u|≤(widthQ:ℝ)) :
    -1/40000 < (RfRate (u:ℂ)).re ∧ (RfRate (u:ℂ)).re < -1/100000 := by
  obtain ⟨hlo,hhi⟩ := real_bounds (residue_rate_ball hu)
  have hl : (-1/40000:ℝ)<(middleResidueRateBall.realLower:ℝ) := by
    simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_lt (K:=ℝ)).mpr middleResidueRateBall_lower
  have hh : (middleResidueRateBall.realUpper:ℝ)<(-1/100000:ℝ) := by
    simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_lt (K:=ℝ)).mpr middleResidueRateBall_upper
  exact ⟨hl.trans_le hlo,hhi.trans_lt hh⟩

/-- The derivative estimate is on the ordinary real derivative of the
actual finite residue, not just on the computed symbolic expression. -/
theorem real_residue_derivative_bounds {u : ℝ} (hu : |u|≤(widthQ:ℝ)) :
    -1/40000 < deriv (fun v : ℝ => (Rf (v:ℂ)).re) u ∧
      deriv (fun v : ℝ => (Rf (v:ℂ)).re) u < -1/100000 := by
  rw [(Rf_real_hasDerivAt (marked_on_bracket hu).1).deriv]
  exact residue_rate_bounds hu

theorem genuine_marked_residue {u : ℝ} (hu : |u|≤(widthQ:ℝ)) :
    Rf (u:ℂ) ≠ 0 ∧
      evalPlane S (point (energy (u:ℂ)) (markRoot (u:ℂ)))=0 ∧
      evalPlane V (point (energy (u:ℂ)) (markRoot (u:ℂ)))≠0 ∧
      evalPlane U (point (energy (u:ℂ)) (markRoot (u:ℂ))) /
        evalPlane V (point (energy (u:ℂ)) (markRoot (u:ℂ))) = Rf (u:ℂ) := by
  have h := (marked_on_bracket hu).1
  have hR : Rf (u:ℂ)≠0 := by
    unfold Rf
    apply div_ne_zero
    · simpa only [atMark, ← eval_atInput] using h.numerator_ne_zero
    · exact atMark_derivative_ne h
  refine ⟨hR,?_⟩
  have hr := physical_Jacobians_at_root (u:ℂ) h.notCenter h.zero h.simple
  simpa only [derivative_atInput, eval_atInput, Rf, atMark] using hr

end SingleResidueQuartic.Finite24
