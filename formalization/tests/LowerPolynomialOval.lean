module

import SingleResidueQuartic.LowerPolynomialOval
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open SingleResidueQuartic SingleResidueQuartic.Lower
open Polynomial Set Filter
open scoped Polynomial Topology

/-! A genuinely quadratic input in BOTH parameters:
A(Z,t)=1+t², B(Z,t)=Z−(1+t²)/4, with J=[−1,1].
Besides applying the general all-t theorem, compute an actual physical
residue and its t-derivative at a nonzero η and the right endpoint. -/

private noncomputable def A : Polynomial (ℂ[X]) := 1 + X^2
private noncomputable def B : Polynomial (ℂ[X]) :=
  C (X-C (1/4 : ℂ)) - C (C (1/4 : ℂ))*X^2

private noncomputable def model : PolynomialOvalLift 2 1 2 where
  A := ⟨A,(natDegree_add_le ..).trans (by simp),by
    intro j
    simp only [A,coeff_add,coeff_one,coeff_X_pow]
    split_ifs <;> simp⟩
  B := ⟨B,(natDegree_sub_le ..).trans (by
    exact max_le (by simp) ((natDegree_C_mul_le ..).trans (by simp))),by
    intro j
    simp only [B,coeff_sub,coeff_C,coeff_C_mul_X_pow]
    split_ifs
    · exact (natDegree_sub_le ..).trans (by
        have h := natDegree_sub_le (X : ℂ[X]) (C (1/4))
        exact max_le (h.trans (by simp)) (by simp))
    · simp
    · simp [natDegree_neg]
    · simp⟩

private theorem model_inputs (t : ℂ) :
    model.A.input t = C (1+t^2) ∧ model.B.input t = X-C ((1+t^2)/4) := by
  constructor
  · simp only [model,PolynomialTrace.input,A,eval_add,eval_one,eval_pow,eval_X,← C_pow]
    rw [← C_1,← C_add]
  · simp only [model,PolynomialTrace.input,B,eval_sub,eval_C,eval_mul,eval_pow,eval_X,← C_pow,← C_mul]
    rw [sub_sub,← C_add]
    congr 2
    ring

/-- Both degree-two coefficients are nonzero; this test cannot be
discharged by using the old affine theorem for the original inputs. -/
example : model.A.polynomial.natDegree = 2 ∧ model.B.polynomial.natDegree = 2 := by
  refine ⟨le_antisymm model.A.parameter_degree ?_,le_antisymm model.B.parameter_degree ?_⟩
  · apply le_natDegree_of_ne_zero
    norm_num [model,A,coeff_add,coeff_one,coeff_X_pow]
  · apply le_natDegree_of_ne_zero
    norm_num [model,B,coeff_sub,coeff_C_mul_X_pow]

private theorem model_disk (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ z, DiskMark (model.A.input (t : ℂ)) (model.B.input (t : ℂ)) z := by
  let a : ℝ := (1+t^2)/4
  have ha : 0 < a ∧ a ≤ 1/2 := by
    dsimp [a]
    have hs : t^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
    exact ⟨by positivity,by linarith⟩
  have hac : ((a : ℝ) : ℂ) = (1+(t:ℂ)^2)/4 := by dsimp [a]; push_cast; ring
  rw [(model_inputs _).1,(model_inputs _).2,← hac]
  refine ⟨(a : ℂ),?_,?_,by simp,by simp,?_,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha.1]
    linarith [ha.2]
  · exact_mod_cast ha.1.ne'
  · simp only [eval_C]
    exact_mod_cast (show (1+t^2 : ℝ) ≠ 0 by positivity)
  · intro z _ hz
    simpa only [eval_sub,eval_X,eval_C,sub_eq_zero] using hz

/-- The full compact interval, not a finite sample of its parameters. -/
example : model.TransferOn (Icc (-1 : ℝ) 1) := by
  exact polynomial_moving_oval_transfer (b := 2) (m := 1) (e := 2) (by decide)
    model.A.polynomial model.B.polynomial model.A.parameter_degree model.B.parameter_degree
    model.A.coefficient_degree model.B.coefficient_degree isCompact_Icc model_disk

private theorem liftPower_small (j : ℕ) (hj : j < 4) :
    liftPower 2 j = (MvPolynomial.X 0 : PlanePolynomial)^j := by
  rw [liftPower_eq]
  split_ifs
  · omega
  · rfl

private theorem shiftedLift_const_small (c : ℂ) :
    shiftedLift 2 1 (C c) = MvPolynomial.C c *
      (MvPolynomial.X 0-MvPolynomial.C Complex.I * shear 2) := by
  rw [← mul_one (C c),shiftedLift_C_mul]
  congr 1
  norm_num [shiftedLift, shiftedBasis, Finset.sum_range_succ, liftCirclePower, splitPower,
    liftHorizontal, Polynomial.coeff_one, Polynomial.coeff_X, liftPower_small 0 (by decide),
    liftPower_small 1 (by decide)]
  ring

private theorem lift_X :
    shiftedLift 2 1 (X : ℂ[X]) = 1 := by
  norm_num [shiftedLift, shiftedBasis, Finset.sum_range_succ, liftCirclePower, splitPower,
    liftHorizontal, Polynomial.coeff_one, Polynomial.coeff_X, liftPower_small 0 (by decide),
    liftPower_small 1 (by decide)]

private theorem clear_linear (r a c : ℂ) :
    clearedRestriction 2 1 r (shiftedLift 2 1 (C a+C c*X)) = C (r*a)+C c*X := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono
  intro z hz
  have hn : z ≠ 0 := by simpa using hz
  change (clearedRestriction 2 1 r (shiftedLift 2 1 (C a+C c*X))).eval z = _
  rw [eval_clearedRestriction r (shiftedLift_flatDegree (by decide) 1 _) hn,
    shiftedLift_add, shiftedLift_C_mul, shiftedLift_const_small, lift_X, pow_one]
  simp only [eval_add,eval_mul,eval_C,eval_X,evalPlane,map_add,map_mul,map_sub,map_one,MvPolynomial.eval_C]
  change z*(a*(evalPlane (MvPolynomial.X 0) (fiberPoint 2 r z) -
    Complex.I*evalPlane (shear 2) (fiberPoint 2 r z)) + c*1) = _
  rw [fiberPoint,evalPlane_X,eval_shear,add_sub_cancel_left]
  unfold flatX flatV
  field_simp
  ring

private theorem model_cleared (p : ℝ × ℝ) :
    model.numerator p = C ((movingRadius p : ℂ)*(1+(p.2:ℂ)^2)) ∧
    model.denominator p = X-C ((movingRadius p : ℂ)*((1+(p.2:ℂ)^2)/4)) := by
  constructor
  · rw [PolynomialOvalLift.numerator, movingParameter, PolynomialTrace.cleared,
      PolynomialTrace.atParameter_cleared,(model_inputs _).1]
    have h := clear_linear (movingRadius p : ℂ) (1+(p.2:ℂ)^2) 0
    simp only [C_0,zero_mul,add_zero] at h
    exact h
  · rw [PolynomialOvalLift.denominator,movingParameter,PolynomialTrace.cleared,
      PolynomialTrace.atParameter_cleared,(model_inputs _).2]
    have h := clear_linear (movingRadius p : ℂ) (-((1+(p.2:ℂ)^2)/4)) 1
    simpa only [C_1,one_mul,mul_neg,C_neg,neg_add_eq_sub] using h

private theorem model_valid (p : ℝ × ℝ) (hp : 0 < movingEnergy p)
    (hinside : movingRadius p * ((1+p.2^2)/4) < 1) : model.Valid p := by
  let r := movingRadius p
  let a : ℝ := (1+p.2^2)/4
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have ha : 0 < a := by dsimp [a]; positivity
  have hra : 0 < r*a := mul_pos hr ha
  have hac : (↑(r*a) : ℂ) = (movingRadius p : ℂ)*((1+(p.2:ℂ)^2)/4) := by
    dsimp [r,a]; push_cast; ring
  have hmark : DiskMark (model.numerator p) (model.denominator p) (↑(r*a) : ℂ) := by
    rw [(model_cleared p).1,(model_cleared p).2,← hac]
    refine ⟨?_,?_,by simp,by simp,?_,?_⟩
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hra]
      exact hinside
    · exact_mod_cast hra.ne'
    · simp only [eval_C]
      exact_mod_cast (show r*(1+p.2^2) ≠ 0 by positivity)
    · intro w _ hw
      simpa only [eval_sub,eval_X,eval_C,sub_eq_zero] using hw
  exact ⟨hp,diskRoot_spec hmark⟩

private theorem actual_residue_near_one {t : ℝ} (ht : t ∈ Ioo (3/4 : ℝ) (5/4)) :
    model.physicalResidue (1/4) t = (1+(1/4:ℂ)*(t:ℂ))*(1+(t:ℂ)^2) := by
  let p : ℝ × ℝ := (1/4,t)
  have hp : 0 < movingEnergy p := by dsimp [p,movingEnergy]; linarith [ht.1]
  have hr : 0 ≤ movingRadius p := Real.sqrt_nonneg _
  have hsq : (movingRadius p)^2 = movingEnergy p := Real.sq_sqrt hp.le
  have hrlt : movingRadius p < 5/4 := by
    have hh : movingEnergy p < (5/4:ℝ)^2 := by dsimp [p,movingEnergy]; linarith [ht.2]
    nlinarith [sq_nonneg (movingRadius p-5/4)]
  have ha : (1+t^2)/4 < 3/4 := by
    nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0 < t+5/4 by linarith [ht.1])]
  have hi : movingRadius p*((1+p.2^2)/4) < 1 := by
    calc
      _ ≤ (5/4:ℝ)*((1+t^2)/4) := mul_le_mul_of_nonneg_right hrlt.le (by positivity)
      _ < (5/4:ℝ)*(3/4) := mul_lt_mul_of_pos_left ha (by norm_num)
      _ < 1 := by norm_num
  have hv := model_valid p hp hi
  have hm := model.physicalOvalMark (by decide) (show p.1 ≠ 0 by norm_num [p]) hv
  change TauCeti.Contour.residue (model.pullback p) (model.root p) = _
  rw [hm.residue,PolynomialOvalLift.residue,(model_cleared p).1,(model_cleared p).2]
  simp only [eval_C,derivative_sub,derivative_X,derivative_C,sub_zero,eval_one,div_one]
  have hc : (movingRadius p : ℂ)^2 = (1+(1/4:ℂ)*(t:ℂ)) := by
    change (movingRadius p)^2 = 1+(1/4:ℝ)*t at hsq
    have h := congrArg Complex.ofReal hsq
    push_cast at h
    exact h
  rw [← hc]
  ring

/-- A nonzero η and the right endpoint of J. The exact derivative 3
includes the quadratic t-dependence as well as the changing radius.
A pointwise equality to a frozen affine polynomial would not suffice. -/
example : model.physicalResidue (1/4) 1 = 5/2 ∧
    deriv (model.physicalResidue (1/4)) 1 = 3 := by
  have hev : model.physicalResidue (1/4) =ᶠ[𝓝 (1 : ℝ)]
      fun t => (1+(1/4:ℂ)*(t:ℂ))*(1+(t:ℂ)^2) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (3/4:ℝ)<1) (by norm_num : (1:ℝ)<5/4)] with t ht
    exact actual_residue_near_one ht
  have hd := hasDerivAt_id (1 : ℂ)
  have h := ((hd.const_mul (1/4:ℂ)).const_add 1).mul ((hd.fun_pow 2).const_add 1)
  have hc : HasDerivAt (fun t : ℂ => (1+(1/4:ℂ)*t)*(1+t^2)) 3 1 := by
    convert h using 1 <;> norm_num [id]
    funext z
    rfl
  have hr : HasDerivAt (fun t : ℝ => (1+(1/4:ℂ)*(t:ℂ))*(1+(t:ℂ)^2)) 3 1 := by
    simpa only [Complex.ofReal_one] using (hc.comp_ofReal (z := 1))
  refine ⟨hev.self_of_nhds.trans (by norm_num),?_⟩
  rw [hev.deriv_eq,hr.deriv]
