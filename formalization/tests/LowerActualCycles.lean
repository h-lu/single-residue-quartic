module

import SingleResidueQuartic.LowerGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds

open SingleResidueQuartic SingleResidueQuartic.Lower PlanarDynamics
open Polynomial Set Filter Metric
open scoped Polynomial Topology

/- The exactly soluble R06 affine lift is used again here, without
a stipulated return map. The helper computations are identical to
tests/LowerMovingOval.lean. -/
private theorem liftPower_small (j : ℕ) (h : j < 4) :
    liftPower 2 j = (MvPolynomial.X 0 : PlanePolynomial)^j := by
  rw [liftPower_eq]
  split_ifs
  · omega
  · rfl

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

private theorem model_energy_valid {η h : ℝ} (he : η≠0) (hh : h∈Ioo (0:ℝ) 4) :
    model.Valid (η,(h-1)/η) := by
  have heq : movingEnergy (η,(h-1)/η)=h := by
    unfold movingEnergy
    field_simp
    ring
  exact (model_valid _ (heq.symm ▸ hh.1) (heq.symm ▸ hh.2)).1

private theorem model_firstVariation (η : ℝ) (he : η≠0) {h : ℝ} (hh : h∈Ioo (0:ℝ) 4) :
    firstVariation (shearedReturn 2 28 1 (model.T η) (model.S η) (Ioo 0 4)) h =
      2*Real.pi*(h*((h-1)/η)) := by
  have hdegree (e : ℝ) : (physicalFieldX 2 28 1 (model.T η) (model.S η) e).totalDegree≤28 ∧
      (physicalFieldY 2 28 1 (model.T η) (model.S η) e).totalDegree≤28 := by
    have hcap := model.degrees (by decide : 2≤2) η
    have ht : (model.T η).totalDegree≤6*(28/14) := hcap.1.trans (by decide)
    have hs : (model.S η).totalDegree≤6*(28/14) := hcap.2.trans (by decide)
    exact ⟨(physicalField_degree (D:=28) (by decide) 1 ht hs e).1,
      (physicalField_degree (D:=28) (by decide) 1 ht hs e).2.1⟩
  have hv := model_energy_valid he hh
  have heq : movingEnergy (η,(h-1)/η)=h := by
    unfold movingEnergy
    field_simp
    ring
  rw [model.actual_firstVariation_eq_residue (by decide) 28 1 he isOpen_Ioo
    (fun h hh => model_energy_valid he hh) hdegree hh,one_mul]
  have hres : model.physicalResidue η h=model.residue (η,(h-1)/η) :=
    (model.physicalOvalMark (by decide) he hv).residue
  rw [hres,model_residue _ (heq.symm ▸ hh.1) (heq.symm ▸ hh.2),heq]
  simp [Complex.mul_re,Complex.add_re]

/-- The actual physical return at a moving radius. The sign is positive
for the chosen orientation, and both radius factors are retained. -/
example : firstVariation (shearedReturn 2 28 1 (model.T (5/4)) (model.S (5/4)) (Ioo 0 4)) (9/4) =
    9*Real.pi/2 := by
  rw [model_firstVariation (5/4) (by norm_num) (by norm_num)]
  ring

/-- The actual variation, not the residue alone, has a simple energy zero. -/
example : let ret := shearedReturn 2 28 1 (model.T (1/4)) (model.S (1/4)) (Ioo 0 4)
    firstVariation ret 1=0 ∧ deriv (firstVariation ret) 1=8*Real.pi := by
  dsimp only
  let ret := shearedReturn 2 28 1 (model.T (1/4)) (model.S (1/4)) (Ioo 0 4)
  have hg : firstVariation ret =ᶠ[𝓝 (1:ℝ)] fun u => 2*Real.pi*(u*((u-1)/(1/4))) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<4)] with u hu
    exact model_firstVariation (1/4) (by norm_num) hu
  have hd : HasDerivAt (fun u : ℝ => 2*Real.pi*(u*((u-1)/(1/4)))) (8*Real.pi) 1 := by
    have H := ((hasDerivAt_id (1:ℝ)).mul (((hasDerivAt_id (1:ℝ)).sub_const 1).div_const (1/4))).const_mul (2*Real.pi)
    convert H using 1
    · rfl
    · simp [id]
      ring
  refine ⟨?_,?_⟩
  · rw [hg.self_of_nhds]
    norm_num
  · rw [hg.deriv_eq,hd.deriv]

private theorem count294 : quarticCount 294=219 := by
  have hp : 0 < 64*Real.pi := by positivity
  have hl : (2:ℝ)*(64*Real.pi) ≤ 441 := by linarith [Real.pi_lt_d2]
  have hu : (441:ℝ) < 3*(64*Real.pi) := by linarith [Real.pi_gt_three]
  have hf : ⌊(441:ℝ)/(64*Real.pi)⌋₊=2 :=
    (Nat.floor_eq_iff (by positivity)).mpr
      ⟨by exact_mod_cast (le_div_iff₀ hp).mpr hl, by exact_mod_cast (div_lt_iff₀ hp).mpr hu⟩
  norm_num [quarticCount,phasesPerGap,hf]

/-- Full existential D=294 specialization: the 219 distinct fixed points
are represented by actual hyperbolic, isolated periodic orbit images in
one nest. There is one rational family and one positive threshold before ε. -/
example : ∃ C : FrozenQuarticCycles 294,
    C.family.Genuine ∧ Fintype.card (QuarticIndex 294)=219 ∧
    ∀ ε∈Ioo 0 C.threshold,
      (219:ℕ∞)≤{h∈C.family.interval | C.family.ret (ε,h)=h}.encard ∧
      ∃ B : ∀ i, ShearedHyperbolicCycle 21 294 (rationalPhase C.circle.phase)
          (C.lift.T C.η) (C.lift.S C.η) C.family.J ε (C.branches i ε),
        OneNest (0,0) (fun i => (B i).image) ∧ ∀ i, (B i).IsActualLimitCycle := by
  obtain ⟨C⟩ := exists_frozen_quartic_cycles (D:=294) (by decide) (by rw [count294]; decide)
  refine ⟨C,C.genuine,(quarticIndex_card 294).trans count294,?_⟩
  intro ε he
  have hn := C.count_actual_fixed_points he
  rw [count294] at hn
  obtain ⟨_,_,B,hnest,hactual⟩ := C.actual_nested_limit_cycles he
  have hc : (shearChart (294/14)).symm (0:ℂ)=(0,0) := by
    change ((0:ℂ).re,(0:ℂ).re^(294/14)+(0:ℂ).im)=(0,0)
    norm_num
  exact ⟨hn,B,hc ▸ hnest,hactual⟩

example : (219:ℕ∞) ≤ fixedPointSup
    (fun x : {F : ResidueReturnFamily 294 // F.Genuine} => x.val) := by
  have h := quarticCount_le_genuine_fixedPointSup (D:=294) (by decide) (by rw [count294]; decide)
  rwa [count294] at h
