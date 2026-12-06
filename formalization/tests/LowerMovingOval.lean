module

import SingleResidueQuartic.LowerMovingWitness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds

open SingleResidueQuartic SingleResidueQuartic.Lower
open Polynomial Set Filter Metric
open scoped Polynomial Topology

private theorem liftPower_small (j : ℕ) (h : j < 4) :
    liftPower 2 j = (MvPolynomial.X 0 : PlanePolynomial)^j := by
  rw [liftPower_eq]
  split_ifs
  · omega
  · rfl

/-- Exercise the nontrivial physical reduction, not just the unit trace. -/
example : liftPower 2 4 =
    MvPolynomial.C 2 * MvPolynomial.X 1 * MvPolynomial.X 0^2 -
      MvPolynomial.X 1^2-MvPolynomial.X 0^2+1 := by
  rw [liftPower_eq]
  rw [ite_eq_left (by decide : 2 ≤ 2 ∧ 2*2 ≤ 4)]
  norm_num only [show 4-2=(2:ℕ) by decide, show 4-2*2=(0:ℕ) by decide, zero_add]
  rw [liftPower_small 2 (by decide),liftPower_small 0 (by decide)]
  ring

/-- A degree-8 trace (b=2,m=4) has a nonzero restored constant term.
The test uses both extreme Laurent exponents after the common shift. -/
example : clearedRestriction 2 4 1 (shiftedLift 2 4 (1+X^8 : ℂ[X])) = 1+X^8 := by
  apply clearedRestriction_shiftedLift_one (by decide)
  exact (natDegree_add_le ..).trans (by simp)

private theorem lift_one :
    shiftedLift 2 1 (1 : ℂ[X]) =
      MvPolynomial.X 0 - MvPolynomial.C Complex.I * shear 2 := by
  norm_num [shiftedLift, shiftedBasis, Finset.sum_range_succ, liftCirclePower, splitPower,
    liftHorizontal, Polynomial.coeff_one, Polynomial.coeff_X, liftPower_small 0 (by decide),
    liftPower_small 1 (by decide)]
  ring

private theorem lift_X :
    shiftedLift 2 1 (X : ℂ[X]) = 1 := by
  norm_num [shiftedLift, shiftedBasis, Finset.sum_range_succ, liftCirclePower, splitPower,
    liftHorizontal, Polynomial.coeff_one, Polynomial.coeff_X, liftPower_small 0 (by decide),
    liftPower_small 1 (by decide)]

private theorem lift_C (c : ℂ) :
    shiftedLift 2 1 (C c) =
      MvPolynomial.C c * (MvPolynomial.X 0 - MvPolynomial.C Complex.I * shear 2) := by
  rw [← mul_one (C c), shiftedLift_C_mul, lift_one]

private theorem clear_C (r c : ℂ) :
    clearedRestriction 2 1 r (shiftedLift 2 1 (C c)) = C (c*r) := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ))).mono
  intro z hz
  have hn : z ≠ 0 := by simpa using hz
  change (clearedRestriction 2 1 r (shiftedLift 2 1 (C c))).eval z = (C (c*r)).eval z
  rw [eval_clearedRestriction r (shiftedLift_flatDegree (by decide) 1 (C c)) hn, lift_C, eval_C, pow_one]
  change z * MvPolynomial.eval (planeCoordinates (fiberPoint 2 r z)) _ = _
  rw [map_mul, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C]
  change z*(c*(evalPlane (MvPolynomial.X 0) (fiberPoint 2 r z) -
    Complex.I*evalPlane (shear 2) (fiberPoint 2 r z))) = _
  rw [fiberPoint,evalPlane_X,eval_shear,add_sub_cancel_left]
  unfold flatX flatV
  field_simp
  ring

private theorem clear_B (r : ℂ) :
    clearedRestriction 2 1 r (shiftedLift 2 1 (X+C (-1/2))) =
      X-C (r/2) := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ))).mono
  intro z hz
  have hn : z ≠ 0 := by simpa using hz
  change (clearedRestriction 2 1 r (shiftedLift 2 1 (X+C (-1/2)))).eval z = (X-C (r/2)).eval z
  rw [eval_clearedRestriction r (shiftedLift_flatDegree (by decide) 1 _) hn,
    shiftedLift_add, lift_X, lift_C, eval_sub, eval_X, eval_C, pow_one]
  change z*MvPolynomial.eval (planeCoordinates (fiberPoint 2 r z)) _ = _
  rw [map_add,map_one,map_mul,map_sub,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_C]
  change z*(1+(-1/2)*(evalPlane (MvPolynomial.X 0) (fiberPoint 2 r z) -
    Complex.I*evalPlane (shear 2) (fiberPoint 2 r z))) = _
  rw [fiberPoint,evalPlane_X,eval_shear,add_sub_cancel_left]
  unfold flatX flatV
  field_simp
  ring

/-- A small exactly soluble affine pencil:
A(Z,t)=i+t, B(Z,t)=Z−1/2. The shift is nontrivial, and the
moving numerator has a factor r, in addition to dZ=r dζ. -/
private noncomputable def model : OvalLift 2 1 :=
  ⟨⟨C Complex.I,1,by simp,by simp⟩,
    ⟨X+C (-1/2),0,(natDegree_add_le ..).trans (by simp),by simp⟩⟩

private theorem model_cleared (p : ℝ × ℝ) :
    model.numerator p = C ((movingRadius p : ℂ)*(Complex.I+(p.2 : ℂ))) ∧
    model.denominator p = X-C ((movingRadius p : ℂ)/2) := by
  have hz : shiftedLift 2 1 (0:ℂ[X])=0 := by simp [shiftedLift]
  have hzero (r : ℂ) : clearedRestriction 2 1 r (shiftedLift 2 1 0)=0 := by
    rw [hz]
    simp [clearedRestriction]
  constructor
  · change clearedAffine 2 1 (C Complex.I) 1 (movingParameter p) = _
    unfold clearedAffine movingParameter
    rw [clear_C, ← C_1, clear_C, one_mul, ← C_mul, ← C_add]
    congr 1
    ring
  · change clearedAffine 2 1 (X+C (-1/2)) 0 (movingParameter p) = _
    unfold clearedAffine movingParameter
    rw [clear_B,hzero,mul_zero,add_zero]

private theorem model_valid (p : ℝ × ℝ) (hp : 0 < movingEnergy p) (h4 : movingEnergy p < 4) :
    model.Valid p ∧ model.root p = (movingRadius p : ℂ)/2 := by
  let r := movingRadius p
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr2 : r^2=movingEnergy p := Real.sq_sqrt hp.le
  have hlt : r<2 := by nlinarith
  have hR : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hmark : DiskMark (model.numerator p) (model.denominator p) ((r:ℂ)/2) := by
    rw [(model_cleared p).1,(model_cleared p).2]
    refine ⟨?_,div_ne_zero hR (by norm_num),by simp [r],by simp,?_,?_⟩
    · rw [norm_div]
      norm_num [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      linarith
    · simp only [eval_C]
      apply mul_ne_zero hR
      intro h
      have hh := congrArg Complex.im h
      simp [Complex.add_im] at hh
    · intro z _ hz
      simp only [eval_sub,eval_X,eval_C] at hz
      exact sub_eq_zero.mp hz
  have hroot := diskRoot_eq hmark
  exact ⟨⟨hp,diskRoot_spec hmark⟩,hroot⟩

private theorem model_residue (p : ℝ × ℝ) (hp : 0 < movingEnergy p) (h4 : movingEnergy p < 4) :
    model.residue p = (movingEnergy p : ℂ)*(Complex.I+(p.2 : ℂ)) := by
  rw [OvalLift.residue,(model_valid p hp h4).2,(model_cleared p).1,(model_cleared p).2]
  simp only [eval_C,derivative_sub,derivative_X,derivative_C,sub_zero,eval_one,div_one]
  have hr : (movingRadius p : ℂ)^2=(movingEnergy p : ℂ) := by exact_mod_cast Real.sq_sqrt hp.le
  rw [← hr]
  ring

/-- An actual nonstationary fiber: h=9/4, r=3/2, ζ=3/4. The
residue is 9(1+i)/4, not 3(1+i)/2. -/
example : model.PhysicalOvalMark (5/4,1) ∧
    model.root (5/4,1) = 3/4 ∧ model.physicalResidue (5/4) (9/4) = (9/4)*(1+Complex.I) := by
  have hp : 0 < movingEnergy (5/4,1) := by norm_num [movingEnergy]
  have h4 : movingEnergy (5/4,1) < 4 := by norm_num [movingEnergy]
  have h := (model_valid (5/4,1) hp h4).1
  have hr : movingRadius (5/4,1) = 3/2 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt hp.le]
    norm_num [movingEnergy]
  refine ⟨model.physicalOvalMark (by decide) (by norm_num) h,?_,?_⟩
  · rw [(model_valid _ hp h4).2,hr]
    norm_num
  · have hh : (9/4:ℝ)=1+(5/4)*1 := by norm_num
    rw [hh, model.physicalResidue_at_energy (by decide) (by norm_num) h,model_residue _ hp h4]
    norm_num [movingEnergy]
    ring

/-- Actual physical-energy derivative at a simple residue zero, for
a fixed positive η. This is not a Poincaré multiplier. -/
example : (model.physicalResidue (1/4) 1).re = 0 ∧
    deriv (fun h => (model.physicalResidue (1/4) h).re) 1 = 4 := by
  have hp : 0 < movingEnergy (1/4,0) := by norm_num [movingEnergy]
  have h4 : movingEnergy (1/4,0) < 4 := by norm_num [movingEnergy]
  have h := (model_valid (1/4,0) hp h4).1
  have hev : (fun t => model.weightedResidue 1 (1/4,t)) =ᶠ[𝓝 (0:ℝ)]
      fun t => (1+(1/4)*t)*t := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1)] with t ht
    have h₁ : 0 < movingEnergy (1/4,t) := by unfold movingEnergy; linarith [ht.1]
    have h₂ : movingEnergy (1/4,t) < 4 := by unfold movingEnergy; linarith [ht.2]
    rw [OvalLift.weightedResidue,one_mul,model_residue _ h₁ h₂]
    simp [movingEnergy,Complex.mul_re,Complex.add_re]
  have hval := hev.self_of_nhds
  have hd : deriv (fun t => (1+(1/4:ℝ)*t)*t) 0=1 := by
    have H : HasDerivAt (fun t : ℝ => (1+(1/4)*t)*t) 1 0 := by
      convert (((hasDerivAt_id (0:ℝ)).const_mul (1/4:ℝ)).const_add 1).mul (hasDerivAt_id 0) using 1
      · rfl
      · norm_num [id]
    exact H.deriv
  have hread := model.physicalReadout (by decide) 1 (by norm_num : (1/4:ℝ)≠0) h
  norm_num at hread
  rw [hread.1,hread.2,hev.deriv_eq,hd]
  exact ⟨by simpa using hval,by norm_num⟩

set_option maxRecDepth 2048 in
/-- Nonvacuous specialization of the assembled lower bound, with one
rational η and 219 distinct simple zeros of the physical residue.
This is a symbolic witness theorem, not a fixed-perturbation certificate. -/
example : ∃ (L : OvalLift 21 441) (η : ℚ) (phase : ℚ) (E : Finset ℝ),
    0 < η ∧ E.card=219 ∧
      (L.T (η:ℝ)).totalDegree ≤ 126 ∧ (L.S (η:ℝ)).totalDegree ≤ 126 ∧
      L.T (η:ℝ) ∈ rationalPlanePolynomials ∧ L.S (η:ℝ) ∈ rationalPlanePolynomials ∧
      ∀ h ∈ E, (rationalPhase phase*L.physicalResidue (η:ℝ) h).re=0 ∧
        deriv (fun u => (rationalPhase phase*L.physicalResidue (η:ℝ) u).re) h ≠ 0 := by
  classical
  obtain ⟨W,L,_,hcard,hrat,hdegree,_,a,c,_,_,_,_,g,_,δ,_,⟨η,hη⟩,hall⟩ :=
    exists_quartic_moving_oval_witness (D := 294) (by decide)
  obtain ⟨_,_,hinj,hzeros⟩ := hall (η:ℝ) hη
  have hp : 0 < 64*Real.pi := by positivity
  have hl : (2:ℝ)*(64*Real.pi) ≤ 441 := by linarith [Real.pi_lt_d2]
  have hu : (441:ℝ) < 3*(64*Real.pi) := by linarith [Real.pi_gt_three]
  have hf : ⌊(441:ℝ)/(64*Real.pi)⌋₊=2 :=
    (Nat.floor_eq_iff (by positivity)).mpr
      ⟨by exact_mod_cast (le_div_iff₀ hp).mpr hl, by exact_mod_cast (div_lt_iff₀ hp).mpr hu⟩
  have hcount : quarticCount 294 = 219 := by
    norm_num [quarticCount, phasesPerGap, hf]
  let E := (Finset.univ : Finset (CrossingIndex 220 441)).image (fun i => 1+(η:ℝ)*g i (η:ℝ))
  refine ⟨L,η,W.phase,E,by exact_mod_cast hη.1,?_,?_,?_,(hrat η).1,(hrat η).2,?_⟩
  · change ((Finset.univ : Finset (CrossingIndex 220 441)).image
      (fun i => 1+(η:ℝ)*g i (η:ℝ))).card=219
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ]
    exact hcard.trans hcount
  · exact (hdegree (η:ℝ)).1
  · exact (hdegree (η:ℝ)).2
  · intro h hh
    change h ∈ (Finset.univ : Finset (CrossingIndex 220 441)).image
      (fun i => 1+(η:ℝ)*g i (η:ℝ)) at hh
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
    exact (hzeros i).2
