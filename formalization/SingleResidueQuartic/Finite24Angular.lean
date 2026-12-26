module

public import SingleResidueQuartic.Finite24Disk
public import SingleResidueQuartic.LowerReferenceFlight
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The holomorphic angular equation on the fixed degree-24 tube

Coefficient conjugation is applied to the physical polynomials, not to the
complex energy variable. The square root is the principal branch on the
right half-plane. The estimates include both terms of the quadratic padding.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Finite24

open SingleResidueQuartic.Lower
open Set Metric

def lambdaRadius : ℝ := 1/2^180
def lambdaStar : ℝ := 1/2^550
def initialRadius : ℝ := 1/2^33
def fieldBound : ℝ := 2^130

/-- The perturbation in the original physical field. -/
def perturbation (l : ℂ) : ℂ := (etaQ : ℂ)*l

def radiusC (u : ℂ) : ℂ := energy u ^ (2⁻¹ : ℂ)

def angularX (θ u : ℂ) : ℂ := radiusC u * Complex.cos θ
def angularV (θ u : ℂ) : ℂ := radiusC u * Complex.sin θ
def angularPoint (θ u : ℂ) : Plane :=
  (angularX θ u, angularX θ u ^ 2 + angularV θ u)
def angularZ (θ u : ℂ) : ℂ := angularX θ u + Complex.I*angularV θ u
def reflectedZ (θ u : ℂ) : ℂ := angularX θ u - Complex.I*angularV θ u

def angularValue (P : PlanePolynomial) (θ u : ℂ) : ℂ :=
  evalPlane P (angularPoint θ u)

/-- Both complex products coincide with conjugates of one another on the real
angular-energy plane. Off that plane they are holomorphic functions. -/
def productPlus (θ u : ℂ) : ℂ :=
  angularValue T θ u * angularValue (conjugatePolynomial S) θ u * angularZ θ u
def productMinus (θ u : ℂ) : ℂ :=
  angularValue (conjugatePolynomial T) θ u * angularValue S θ u * reflectedZ θ u

def angularBase (θ u : ℂ) : ℂ :=
  angularValue S θ u * angularValue (conjugatePolynomial S) θ u

def complexK (l θ u : ℂ) : ℂ :=
  angularBase θ u -
    perturbation l * ((productPlus θ u-productMinus θ u)/(2*Complex.I))/(2*energy u) +
    (perturbation l)^2 * angularX θ u ^ 25 / (2*energy u)

def complexN (l θ u : ℂ) : ℂ :=
  (productPlus θ u+productMinus θ u)/2 +
    perturbation l * angularX θ u ^ 24 * angularV θ u

/-- The equation in the original angle is u' = λ Φ. -/
def angularPhi (l θ u : ℂ) : ℂ := complexN l θ u / complexK l θ u

theorem energy_near_one {u : ℂ} (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    ‖energy u-1‖ < (etaQ : ℝ) := by
  rw [energy, add_sub_cancel_left, norm_mul]
  have he : ‖(etaQ : ℂ)‖ = (etaQ : ℝ) := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num [etaQ])]
  rw [he]
  have h := norm_add_le (1/2 : ℂ) u
  rw [show ‖(1/2 : ℂ)‖ = (1/2 : ℝ) by rw [norm_div]; norm_num] at h
  have hr : (tubeQ : ℝ) < 1/2 := by norm_num [tubeQ]
  exact mul_lt_of_lt_one_right (by norm_num [etaQ]) (by linarith)

theorem energy_re_pos {u : ℂ} (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    0 < (energy u).re := by
  have h := Complex.abs_re_le_norm (energy u-1)
  rw [Complex.sub_re, Complex.one_re] at h
  have ht := energy_near_one hu
  have he : (etaQ : ℝ) < 1/2 := by norm_num [etaQ]
  linarith [(abs_le.mp h).1]

theorem energy_norm_lower {u : ℂ} (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    (1/2 : ℝ) < ‖energy u‖ := by
  have h := norm_le_insert' (1 : ℂ) (energy u)
  rw [norm_one, norm_sub_rev] at h
  have h' := energy_near_one hu
  have he : (etaQ : ℝ) < 1/2 := by norm_num [etaQ]
  linarith

theorem radiusC_sq (u : ℂ) : radiusC u ^ 2 = energy u := by
  exact Complex.cpow_ofNat_inv_pow _ 2

theorem radiusC_conj {u : ℂ} (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    radiusC ((starRingEnd ℂ) u) = (starRingEnd ℂ) (radiusC u) := by
  have he : energy ((starRingEnd ℂ) u) = (starRingEnd ℂ) (energy u) := by
    simp [energy, map_ofNat]
  unfold radiusC
  rw [he, Complex.conj_cpow _ _ (Complex.slitPlane_arg_ne_pi
    (Complex.mem_slitPlane_iff.mpr (Or.inl (energy_re_pos hu))))]
  simp [map_ofNat]

theorem radiusC_norm_sq (u : ℂ) : ‖radiusC u‖^2 = ‖energy u‖ := by
  rw [← norm_pow, radiusC_sq]

theorem flat_coordinates_sq (θ u : ℂ) :
    angularX θ u ^ 2 + angularV θ u ^ 2 = energy u := by
  rw [angularX, angularV, mul_pow, mul_pow, ← mul_add, Complex.cos_sq_add_sin_sq,
    mul_one, radiusC_sq]

theorem angularZ_norm (θ : ℝ) (u : ℂ) : ‖angularZ θ u‖ = ‖radiusC u‖ := by
  have he : angularZ θ u = radiusC u * Complex.exp ((θ : ℂ)*Complex.I) := by
    rw [angularZ, angularX, angularV, Complex.exp_mul_I]
    ring
  rw [he, norm_mul, Complex.norm_exp]
  simp

theorem reflectedZ_norm (θ : ℝ) (u : ℂ) : ‖reflectedZ θ u‖ = ‖radiusC u‖ := by
  have he : reflectedZ θ u = angularZ (-(θ : ℂ)) u := by
    simp [reflectedZ, angularZ, angularX, angularV, sub_eq_add_neg]
  rw [he, ← Complex.ofReal_neg, angularZ_norm]

theorem angularPoint_eq_point (θ u : ℂ) (hz : angularZ θ u ≠ 0) :
    angularPoint θ u = point (energy u) (angularZ θ u) := by
  have h := flat_coordinates_sq θ u
  have hx : unscaledX (energy u) (angularZ θ u) = angularX θ u := by
    unfold unscaledX
    field_simp
    unfold angularZ
    linear_combination -h + angularV θ u ^ 2 * Complex.I_sq
  have hv : unscaledV (energy u) (angularZ θ u) = angularV θ u := by
    unfold unscaledV
    field_simp
    unfold angularZ
    linear_combination h - angularV θ u ^ 2 * Complex.I_sq
  rw [angularPoint, point, hx, hv]

theorem angularPoint_conj (θ : ℝ) {u : ℂ} (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    angularPoint θ ((starRingEnd ℂ) u) = star (angularPoint θ u) := by
  have hx : angularX θ ((starRingEnd ℂ) u) = (starRingEnd ℂ) (angularX θ u) := by
    rw [angularX, angularX, radiusC_conj hu, map_mul, ← Complex.ofReal_cos, Complex.conj_ofReal]
  have hv : angularV θ ((starRingEnd ℂ) u) = (starRingEnd ℂ) (angularV θ u) := by
    rw [angularV, angularV, radiusC_conj hu, map_mul, ← Complex.ofReal_sin, Complex.conj_ofReal]
  apply Prod.ext
  · exact hx
  · change angularX θ ((starRingEnd ℂ) u) ^ 2 + angularV θ ((starRingEnd ℂ) u) =
      (starRingEnd ℂ) (angularX θ u ^ 2 + angularV θ u)
    rw [hx,hv,map_add,map_pow]

theorem reflected_value (P : PlanePolynomial) (θ : ℝ) {u : ℂ}
    (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    angularValue (conjugatePolynomial P) θ u =
      star (angularValue P θ ((starRingEnd ℂ) u)) := by
  have huc : ‖(starRingEnd ℂ) u‖ ≤ (tubeQ : ℝ) := by simpa using hu
  have hh := angularPoint_conj θ huc
  rw [show (starRingEnd ℂ) ((starRingEnd ℂ) u) = u by simp] at hh
  unfold angularValue
  rw [← eval_conjugatePolynomial, ← hh]

theorem angular_value_bounds (θ : ℝ) {u : ℂ} (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    (1/2^20 : ℝ) < ‖angularValue S θ u‖ ∧
      ‖angularValue S θ u‖ < 2^40 ∧ ‖angularValue T θ u‖ < 2^40 := by
  have hzsq : ‖angularZ θ u‖^2 = ‖energy u‖ := by
    rw [angularZ_norm, radiusC_norm_sq]
  have hzlo := (tube_radial_bounds hu hzsq).1
  have hz : angularZ θ u ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hzlo
    norm_num at hzlo
  simpa only [angularValue, angularPoint_eq_point θ u hz] using
    physical_tube_coefficient_bounds hu hzsq

theorem reflected_value_bounds (θ : ℝ) {u : ℂ} (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    (1/2^20 : ℝ) < ‖angularValue (conjugatePolynomial S) θ u‖ ∧
      ‖angularValue (conjugatePolynomial S) θ u‖ < 2^40 ∧
      ‖angularValue (conjugatePolynomial T) θ u‖ < 2^40 := by
  simpa only [reflected_value S θ hu, reflected_value T θ hu, norm_star] using
    angular_value_bounds θ (u := (starRingEnd ℂ) u) (by simpa using hu)

theorem angular_coordinate_bounds (θ : ℝ) {u : ℂ} (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    ‖angularZ θ u‖ < 2 ∧ ‖reflectedZ θ u‖ < 2 ∧
      ‖angularX θ u‖ < 2 ∧ ‖angularV θ u‖ < 2 := by
  have hr : ‖radiusC u‖ < 2 := by
    have h := (tube_radial_bounds hu (radiusC_norm_sq u)).2.1
    linarith
  refine ⟨by rwa [angularZ_norm], by rwa [reflectedZ_norm], ?_, ?_⟩
  · rw [angularX, norm_mul, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one θ)).trans_lt hr
  · rw [angularV, norm_mul, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one θ)).trans_lt hr

theorem angularBase_lower (θ : ℝ) {u : ℂ} (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    (1/2^40 : ℝ) < ‖angularBase θ u‖ := by
  rw [angularBase, norm_mul]
  have h := mul_lt_mul_of_pos (angular_value_bounds θ hu).1 (reflected_value_bounds θ hu).1
    (by norm_num) ((by norm_num : (0:ℝ) < 1/2^20).trans (reflected_value_bounds θ hu).1)
  exact (show (1/2^40 : ℝ) = (1/2^20)*(1/2^20) by norm_num) ▸ h

private theorem perturbation_small {l : ℂ} (hl : ‖l‖ ≤ lambdaRadius) :
    ‖perturbation l‖ < (1/2^140 : ℝ) := by
  rw [perturbation, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  have he : 0 < (etaQ : ℝ) := by norm_num [etaQ]
  rw [abs_of_pos he]
  exact (mul_le_mul_of_nonneg_left hl he.le).trans_lt (by norm_num [etaQ, lambdaRadius])

private theorem products_bound (θ : ℝ) {u : ℂ} (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    ‖productPlus θ u‖ ≤ (2^81 : ℝ) ∧ ‖productMinus θ u‖ ≤ 2^81 := by
  obtain ⟨_, hs, ht⟩ := angular_value_bounds θ hu
  obtain ⟨_, hsc, htc⟩ := reflected_value_bounds θ hu
  obtain ⟨hz, hzc, _, _⟩ := angular_coordinate_bounds θ hu
  constructor
  · rw [productPlus, norm_mul, norm_mul]
    calc
      _ ≤ (2^40 : ℝ)*2^40*2 := by gcongr
      _ = _ := by norm_num
  · rw [productMinus, norm_mul, norm_mul]
    calc
      _ ≤ (2^40 : ℝ)*2^40*2 := by gcongr
      _ = _ := by norm_num

private theorem parts_bound (θ : ℝ) {u : ℂ} (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    ‖(productPlus θ u+productMinus θ u)/2‖ ≤ (2^81 : ℝ) ∧
      ‖(productPlus θ u-productMinus θ u)/(2*Complex.I)‖ ≤ 2^81 := by
  obtain ⟨hp, hm⟩ := products_bound θ hu
  constructor
  · rw [norm_div, Complex.norm_ofNat]
    exact (div_le_div_of_nonneg_right (norm_add_le ..) (by norm_num)).trans (by linarith)
  · rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    exact (div_le_div_of_nonneg_right (norm_sub_le ..) (by norm_num)).trans (by linarith)

private theorem energy_twice_norm {u : ℂ} (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    1 < ‖2*energy u‖ := by
  rw [norm_mul, Complex.norm_ofNat]
  linarith [energy_norm_lower hu]

theorem complexK_perturbation_bound (θ : ℝ) {l u : ℂ}
    (hl : ‖l‖ ≤ lambdaRadius) (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    ‖complexK l θ u-angularBase θ u‖ < (1/2^41 : ℝ) := by
  have he := perturbation_small hl
  have hh := energy_twice_norm hu
  obtain ⟨_, hi⟩ := parts_bound θ hu
  obtain ⟨_, _, hx, _⟩ := angular_coordinate_bounds θ hu
  rw [complexK, show angularBase (θ : ℂ) u -
      perturbation l * ((productPlus θ u-productMinus θ u)/(2*Complex.I))/(2*energy u) +
      perturbation l^2 * angularX θ u^25/(2*energy u) - angularBase θ u =
      -(perturbation l * ((productPlus θ u-productMinus θ u)/(2*Complex.I))/(2*energy u)) +
      perturbation l^2 * angularX θ u^25/(2*energy u) by ring]
  refine (norm_add_le ..).trans_lt ?_
  rw [norm_neg, norm_div, norm_div, norm_mul (perturbation l), norm_mul ((perturbation l)^2), norm_pow, norm_pow]
  calc
    _ ≤ (1/2^140 : ℝ)*2^81/1 + (1/2^140)^2*2^25/1 := by
      gcongr
    _ < _ := by norm_num

theorem complexK_lower (θ : ℝ) {l u : ℂ}
    (hl : ‖l‖ ≤ lambdaRadius) (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    (1/2^41 : ℝ) < ‖complexK l θ u‖ := by
  have hd := complexK_perturbation_bound θ hl hu
  have hb := angularBase_lower θ hu
  have ht := norm_le_insert' (angularBase θ u) (complexK l θ u)
  rw [norm_sub_rev] at ht
  linarith

theorem angularPhi_bound (θ : ℝ) {l u : ℂ}
    (hl : ‖l‖ ≤ lambdaRadius) (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    ‖angularPhi l θ u‖ < fieldBound := by
  have he := perturbation_small hl
  obtain ⟨hr, _⟩ := parts_bound θ hu
  obtain ⟨_, _, hx, hv⟩ := angular_coordinate_bounds θ hu
  have hN : ‖complexN l θ u‖ ≤ (2^81 : ℝ) + (1/2^140)*2^24*2 := by
    unfold complexN
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    gcongr
  rw [angularPhi, norm_div]
  calc
    _ ≤ ((2^81 : ℝ)+(1/2^140)*2^24*2)/(1/2^41) := by
      gcongr
      exact (complexK_lower θ hl hu).le
    _ < fieldBound := by norm_num [fieldBound]

/-! Holomorphicity is local in all three complex variables; real angles
are only used for the uniform numerical bounds. -/

theorem radiusC_analyticAt {u : ℂ} (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    AnalyticAt ℂ radiusC u := by
  have hh : AnalyticAt ℂ energy u := by unfold energy; fun_prop
  exact hh.cpow (analyticAt_const (v := (2⁻¹ : ℂ))) (Complex.mem_slitPlane_iff.mpr (Or.inl (energy_re_pos hu)))

/-- The state equation is holomorphic on a neighborhood of every point of
the closed parameter/state tube at every real angle. -/
theorem angularPhi_analyticAt (θ : ℝ) {l u : ℂ}
    (hl : ‖l‖ ≤ lambdaRadius) (hu : ‖u‖ ≤ (tubeQ : ℝ)) :
    AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => angularPhi q.2.1 q.1 q.2.2)
      ((θ : ℂ),l,u) := by
  let q₀ : ℂ × ℂ × ℂ := ((θ : ℂ),l,u)
  have hsnd : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2) q₀ := analyticAt_snd
  have huArg : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2.2) q₀ :=
    (analyticAt_snd (𝕜 := ℂ) (p := (l,u))).fun_comp_of_eq hsnd rfl
  have hlArg : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2.1) q₀ :=
    (analyticAt_fst (𝕜 := ℂ) (p := (l,u))).fun_comp_of_eq hsnd rfl
  have hr : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => radiusC q.2.2) q₀ :=
    (radiusC_analyticAt hu).fun_comp_of_eq huArg rfl
  have hx : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => angularX q.1 q.2.2) q₀ := by
    unfold angularX
    exact hr.mul (Complex.analyticAt_cos.comp analyticAt_fst)
  have hv : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => angularV q.1 q.2.2) q₀ := by
    unfold angularV
    exact hr.mul (Complex.analyticAt_sin.comp analyticAt_fst)
  have hp : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => angularPoint q.1 q.2.2) q₀ :=
    hx.prod ((hx.pow 2).add hv)
  have hval (P : PlanePolynomial) :
      AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => angularValue P q.1 q.2.2) q₀ :=
    (analyticAt_evalPlane P _).comp hp
  have hz : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => angularZ q.1 q.2.2) q₀ :=
    hx.add (analyticAt_const.mul hv)
  have hzc : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => reflectedZ q.1 q.2.2) q₀ :=
    hx.sub (analyticAt_const.mul hv)
  have hplus : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => productPlus q.1 q.2.2) q₀ :=
    ((hval T).mul (hval (conjugatePolynomial S))).mul hz
  have hminus : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => productMinus q.1 q.2.2) q₀ :=
    ((hval (conjugatePolynomial T)).mul (hval S)).mul hzc
  have hb : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => angularBase q.1 q.2.2) q₀ :=
    (hval S).mul (hval (conjugatePolynomial S))
  have he : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => perturbation q.2.1) q₀ := by
    exact analyticAt_const.mul hlArg
  have hh : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => 2*energy q.2.2) q₀ := by
    exact analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul (analyticAt_const.add huArg)))
  have hhn : (2:ℂ)*energy u ≠ 0 := by
    intro h
    have hh := energy_twice_norm hu
    rw [h, norm_zero] at hh
    norm_num at hh
  have hN : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => complexN q.2.1 q.1 q.2.2) q₀ := by
    unfold complexN
    exact ((hplus.add hminus).div analyticAt_const (by norm_num)).add
      ((he.mul (hx.pow 24)).mul hv)
  have hK : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => complexK q.2.1 q.1 q.2.2) q₀ := by
    unfold complexK
    exact (hb.sub ((he.mul ((hplus.sub hminus).div analyticAt_const (by norm_num))).div hh hhn)).add
      (((he.pow 2).mul (hx.pow 25)).div hh hhn)
  have hKn : complexK l θ u ≠ 0 := by
    intro h
    have hh := complexK_lower θ hl hu
    rw [h, norm_zero] at hh
    norm_num at hh
  exact hN.div hK hKn

/-! Identification on the real plane, with the original field and clock. -/

theorem energy_ofReal (u : ℝ) : energy (u : ℂ) = (hReal u : ℂ) := by
  simp [energy,hReal,Complex.ofReal_ratCast]

theorem radiusC_real {u : ℝ} (hu : |u| ≤ (tubeQ : ℝ)) :
    radiusC (u : ℂ) = (Real.sqrt (hReal u) : ℂ) := by
  have hh : 0 < hReal u := by
    have hp := energy_re_pos (u := (u : ℂ)) (by simpa using hu)
    simpa only [energy_ofReal, Complex.ofReal_re] using hp
  rw [radiusC, energy_ofReal, Real.sqrt_eq_rpow, Complex.ofReal_cpow hh.le]
  congr 1
  norm_num

theorem angularPoint_real (θ : ℝ) {u : ℝ} (hu : |u| ≤ (tubeQ : ℝ)) :
    angularPoint θ u = realPoint (anglePoint 2 (hReal u) θ) := by
  simp [angularPoint, angularX, angularV, radiusC_real hu, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, realPoint, anglePoint, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_pow]

private theorem angularZ_real (θ : ℝ) {u : ℝ} (hu : |u| ≤ (tubeQ : ℝ)) :
    angularZ θ u = realCoordinate 2 (anglePoint 2 (hReal u) θ) ∧
      reflectedZ θ u = star (realCoordinate 2 (anglePoint 2 (hReal u) θ)) := by
  simp only [angularZ, reflectedZ, angularX, angularV, radiusC_real hu,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, realCoordinate, anglePoint_flatV]
  constructor <;> apply Complex.ext <;>
    simp [anglePoint, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

private theorem angular_products_real (θ : ℝ) {u : ℝ} (hu : |u| ≤ (tubeQ : ℝ)) :
    let q := anglePoint 2 (hReal u) θ
    productPlus θ u = weightedProduct 1 T S q * realCoordinate 2 q ∧
    productMinus θ u = star (weightedProduct 1 T S q * realCoordinate 2 q) ∧
    angularBase θ u = (speedFactor S q : ℂ) := by
  obtain ⟨hz,hzc⟩ := angularZ_real θ hu
  simp only [productPlus, productMinus, angularBase, angularValue, angularPoint_real θ hu,
    conjugate_at_real, hz, hzc, weightedProduct, one_mul, evalPhysical, speedFactor]
  constructor
  · trivial
  · constructor
    · simp [star_mul, mul_comm, mul_left_comm]
    · exact Complex.mul_conj _

private theorem complex_parts (z : ℂ) :
    (z+star z)/2 = (z.re : ℂ) ∧ (z-star z)/(2*Complex.I) = (z.im : ℂ) := by
  constructor
  · apply (div_eq_iff (by norm_num : (2:ℂ) ≠ 0)).mpr
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  · apply (div_eq_iff (by simp : (2:ℂ)*Complex.I ≠ 0)).mpr
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring

theorem complexK_real (l θ : ℝ) {u : ℝ} (hu : |u| ≤ (tubeQ : ℝ)) :
    complexK l θ u =
      (angularK 2 24 1 T S ((etaQ : ℝ)*l) (anglePoint 2 (hReal u) θ) : ℂ) := by
  obtain ⟨hp,hm,hb⟩ := angular_products_real θ hu
  let q := anglePoint 2 (hReal u) θ
  have hh : 0 < hReal u := by
    simpa only [energy_ofReal, Complex.ofReal_re] using
      energy_re_pos (u := (u : ℂ)) (by simpa using hu)
  have hx : angularX θ u = (q.1 : ℂ) := congrArg Prod.fst (angularPoint_real θ hu)
  rw [complexK, hp, hm, hb, (complex_parts _).2, energy_ofReal, hx]
  unfold angularK perturbation
  rw [anglePoint_energy 2 hh.le]
  push_cast
  rfl

theorem complexN_real (l θ : ℝ) {u : ℝ} (hu : |u| ≤ (tubeQ : ℝ)) :
    complexN l θ u =
      ((energyRate 2 24 1 T S ((etaQ : ℝ)*l) (anglePoint 2 (hReal u) θ) / 2 : ℝ) : ℂ) := by
  obtain ⟨hp,hm,_⟩ := angular_products_real θ hu
  let q := anglePoint 2 (hReal u) θ
  have hx : angularX θ u = (q.1 : ℂ) := congrArg Prod.fst (angularPoint_real θ hu)
  have hv : angularV θ u = (flatVReal 2 q : ℂ) := by
    simp [q, angularV, radiusC_real hu, ← Complex.ofReal_sin, Complex.ofReal_mul]
  rw [complexN, hp, hm, (complex_parts _).1, hx, hv]
  unfold energyRate perturbation
  push_cast
  ring

theorem angularPhi_real (l θ : ℝ) {u : ℝ} (hu : |u| ≤ (tubeQ : ℝ)) :
    angularPhi l θ u =
      ((energyRate 2 24 1 T S ((etaQ : ℝ)*l) (anglePoint 2 (hReal u) θ) /
        (2*angularK 2 24 1 T S ((etaQ : ℝ)*l) (anglePoint 2 (hReal u) θ)) : ℝ) : ℂ) := by
  rw [angularPhi, complexN_real l θ hu, complexK_real l θ hu]
  push_cast
  ring

theorem angularK_real_positive (l θ : ℝ) {u : ℝ}
    (hl : |l| ≤ lambdaRadius) (hu : |u| ≤ (tubeQ : ℝ)) :
    0 < angularK 2 24 1 T S ((etaQ : ℝ)*l) (anglePoint 2 (hReal u) θ) := by
  have hd := complexK_perturbation_bound θ (l := (l : ℂ)) (u := (u : ℂ))
    (by simpa using hl) (by simpa using hu)
  have hb := angularBase_lower θ (u := (u : ℂ)) (by simpa using hu)
  have hbase := (angular_products_real θ hu).2.2
  rw [hbase, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ speedFactor S _ from Complex.normSq_nonneg _)] at hb
  rw [complexK_real l θ hu, hbase, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd
  linarith [(abs_lt.mp hd).1]

/-- The frozen multiplier of the angular equation corresponds to exactly
the published epsilon, not an unspecified sufficiently small perturbation. -/
theorem perturbation_at_lambdaStar :
    (etaQ : ℝ)*lambdaStar = (epsilonQ : ℝ) := by
  have hl : lambdaStar = ((1/2^550 : ℚ) : ℝ) := by
    simp only [lambdaStar, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat]
  rw [hl]
  rw [← Rat.cast_mul]
  congr 1
  decide +kernel

end SingleResidueQuartic.Finite24
