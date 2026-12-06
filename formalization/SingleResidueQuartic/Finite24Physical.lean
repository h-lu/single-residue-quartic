module

public import SingleResidueQuartic.Finite24Comparison
public import SingleResidueQuartic.PositiveIntervalClock
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The physical first return of the computed angular flight

The positive clock is constructed from the actual varying energy, not from
the unperturbed circle. The physical-plane derivative is verified before
reparametrizing by this clock.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Finite24

open Set Filter SingleResidueQuartic.Lower
open scoped Topology ContDiff

def realAngularState (l u θ : ℝ) : ℝ :=
  (angularSolution ((l : ℂ),(u : ℂ)) θ).re

def realAngularPoint (l u θ : ℝ) : ℝ × ℝ :=
  anglePoint 2 (hReal (realAngularState l u θ)) θ

def realAngularSpeed (l u θ : ℝ) : ℝ :=
  2*angularK 2 24 1 T S ((etaQ : ℝ)*l) (realAngularPoint l u θ)

theorem realAngularState_in_tube {l u : ℝ}
    (hp : ((l:ℂ),(u:ℂ)) ∈ flowDomain) (θ : ℝ) :
    |realAngularState l u θ| < (tubeQ : ℝ) :=
  (Complex.abs_re_le_norm _).trans_lt (angularSolution_in_tube hp θ)

theorem realAngularEnergy_pos {l u : ℝ} (hp : ((l:ℂ),(u:ℂ)) ∈ flowDomain) (θ : ℝ) :
    0 < hReal (realAngularState l u θ) := by
  have h := energy_re_pos (u := (realAngularState l u θ : ℂ))
    (by simpa using (realAngularState_in_tube hp θ).le)
  simpa only [energy_ofReal, Complex.ofReal_re] using h

theorem realAngularPoint_energy {l u : ℝ} (hp : ((l:ℂ),(u:ℂ)) ∈ flowDomain) (θ : ℝ) :
    realEnergy 2 (realAngularPoint l u θ) = hReal (realAngularState l u θ) :=
  anglePoint_energy 2 (realAngularEnergy_pos hp θ).le θ

theorem realAngularSpeed_pos {l u : ℝ} (hp : ((l:ℂ),(u:ℂ)) ∈ flowDomain) (θ : ℝ) :
    0 < realAngularSpeed l u θ :=
  mul_pos (by norm_num) (angularK_real_positive l θ
    (by simpa using ((flowDomain_iff _).mp hp).1.le) (realAngularState_in_tube hp θ).le)

theorem continuous_realAngularState (l u : ℝ) : Continuous (realAngularState l u) :=
  Complex.continuous_re.comp (continuous_angularSolution _)

theorem continuous_realAngularPoint (l u : ℝ) : Continuous (realAngularPoint l u) := by
  have h : Continuous (fun θ : ℝ => (hReal (realAngularState l u θ),θ)) := by
    unfold hReal
    exact (continuous_const.add (continuous_const.mul
      (continuous_const.add (continuous_realAngularState l u)))).prodMk continuous_id
  exact (continuous_anglePoint 2).comp h

set_option maxHeartbeats 1000000 in
theorem continuous_realAngularSpeed {l u : ℝ} (hp : ((l:ℂ),(u:ℂ)) ∈ flowDomain) :
    Continuous (realAngularSpeed l u) := by
  apply continuous_iff_continuousAt.2
  intro θ
  have he : 0 < realEnergy 2 (realAngularPoint l u θ) := by
    rw [realAngularPoint_energy hp]
    exact realAngularEnergy_pos hp θ
  let f : ℝ → ℝ × (ℝ × ℝ) := fun t => ((etaQ:ℝ)*l,realAngularPoint l u t)
  have hf : Continuous f := continuous_const.prodMk (continuous_realAngularPoint l u)
  have h := continuousAt_angularK 2 24 1 T S (f θ) he
  have hk : ContinuousAt (fun t => angularK 2 24 1 T S (f t).1 (f t).2) θ :=
    h.comp hf.continuousAt
  exact continuousAt_const.mul hk

theorem realAngularState_equation {l u θ : ℝ}
    (hp : ((l:ℂ),(u:ℂ)) ∈ flowDomain) (ht : θ ∈ Icc 0 (2*Real.pi)) :
    HasDerivWithinAt (realAngularState l u)
      (l*(energyRate 2 24 1 T S ((etaQ:ℝ)*l) (realAngularPoint l u θ) /
        realAngularSpeed l u θ)) (Icc 0 (2*Real.pi)) θ := by
  have hd := angularSolution_equation hp ht
  have hz : (realAngularState l u θ : ℂ) = angularSolution ((l:ℂ),(u:ℂ)) θ := by
    apply Complex.ext
    · rfl
    · simpa using (angularSolution_real hp θ).symm
  rw [← hz,angularPhi_real l θ (realAngularState_in_tube hp θ).le] at hd
  let Q := energyRate 2 24 1 T S ((etaQ:ℝ)*l) (realAngularPoint l u θ) / realAngularSpeed l u θ
  have hd' : HasDerivWithinAt (angularSolution ((l:ℂ),(u:ℂ)))
      ((l*Q : ℝ) : ℂ) (Icc 0 (2*Real.pi)) θ := by
    rw [Complex.ofReal_mul]
    exact hd
  have he := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt θ hd'
  simpa only [Complex.reCLM_apply,Complex.ofReal_re,Function.comp_def,Q,realAngularState] using! he

private theorem realAngularEnergy_equation {l u θ : ℝ}
    (hp : ((l:ℂ),(u:ℂ)) ∈ flowDomain) (ht : θ ∈ Icc 0 (2*Real.pi)) :
    HasDerivWithinAt (fun t => hReal (realAngularState l u t))
      (((etaQ:ℝ)*l)*energyRate 2 24 1 T S ((etaQ:ℝ)*l) (realAngularPoint l u θ) /
        realAngularSpeed l u θ) (Icc 0 (2*Real.pi)) θ := by
  have hd := (((realAngularState_equation hp ht).const_add (1/2)).const_mul (etaQ:ℝ)).const_add 1
  apply hd.congr_deriv
  ring

/-- The radial and angular components of the exact physical polynomial
field, including the padding, after differentiating the shear. -/
private theorem physical_rate_pair (e : ℝ) (q : ℝ × ℝ) (hh : 0 < realEnergy 2 q) :
    let F := physicalField 2 24 1 T S e q
    let v := flatVReal 2 q
    let V := F.2-shearSlope 2 q*F.1
    q.1*F.1+v*V = e*energyRate 2 24 1 T S e q/2 ∧
      q.1*V-v*F.1 = (2*angularK 2 24 1 T S e q)*realEnergy 2 q := by
  obtain ⟨h₀,h₁⟩ := physicalField_flat 2 24 1 T S e q
  dsimp only
  constructor
  · rw [h₁,h₀]
    simp [energyRate,realCoordinate,Complex.mul_re]
    ring
  · have h := angularVelocity_eq 2 24 1 T S e q hh
    rw [Complex.div_im,realCoordinate_normSq,← sub_div] at h
    have he := (div_eq_iff hh.ne').mp h
    simpa only [flatVelocity,realCoordinate,mul_comm] using he

/-- The varying-radius angle curve has precisely the physical vector
field divided by its positive angular speed. -/
theorem realAngularPoint_equation {l u θ : ℝ}
    (hp : ((l:ℂ),(u:ℂ)) ∈ flowDomain) (ht : θ ∈ Icc 0 (2*Real.pi)) :
    HasDerivWithinAt (realAngularPoint l u)
      ((realAngularSpeed l u θ)⁻¹ • physicalField 2 24 1 T S ((etaQ:ℝ)*l) (realAngularPoint l u θ))
      (Icc 0 (2*Real.pi)) θ := by
  let q := realAngularPoint l u θ
  let e := (etaQ:ℝ)*l
  let speed := realAngularSpeed l u θ
  let h := hReal (realAngularState l u θ)
  let dh := e*energyRate 2 24 1 T S e q/speed
  let r := Real.sqrt h
  let dr := dh/(2*r)
  let x' := dr*Real.cos θ-r*Real.sin θ
  let v' := dr*Real.sin θ+r*Real.cos θ
  let V := flatVReal 2 q
  let X := q.1
  let F := physicalField 2 24 1 T S e q
  let FV := F.2-shearSlope 2 q*F.1
  have hh : 0 < h := realAngularEnergy_pos hp θ
  have hr : 0 < r := Real.sqrt_pos.mpr hh
  have hspeed : 0 < speed := realAngularSpeed_pos hp θ
  have hE : realEnergy 2 q = h := realAngularPoint_energy hp θ
  have hr2 : r^2=h := Real.sq_sqrt hh.le
  have hX : X = r*Real.cos θ := rfl
  have hV : V = r*Real.sin θ := anglePoint_flatV 2 h θ
  have hd : HasDerivWithinAt (fun t => hReal (realAngularState l u t)) dh (Icc 0 (2*Real.pi)) θ :=
    realAngularEnergy_equation hp ht
  have hdr : HasDerivWithinAt (fun t => Real.sqrt (hReal (realAngularState l u t))) dr
      (Icc 0 (2*Real.pi)) θ := hd.sqrt hh.ne'
  have hdx := hdr.mul (Real.hasDerivAt_cos θ).hasDerivWithinAt
  have hdv := hdr.mul (Real.hasDerivAt_sin θ).hasDerivWithinAt
  have hxD : HasDerivWithinAt (fun t => (realAngularPoint l u t).1) x' (Icc 0 (2*Real.pi)) θ := by
    apply hdx.congr_deriv
    change dr*Real.cos θ+r*(-Real.sin θ)=_
    unfold x'
    ring
  have hvD : HasDerivWithinAt (fun t => Real.sqrt (hReal (realAngularState l u t))*Real.sin t)
      v' (Icc 0 (2*Real.pi)) θ := hdv
  have hpath : HasDerivWithinAt (realAngularPoint l u) (x',2*X*x'+v')
      (Icc 0 (2*Real.pi)) θ := by
    apply (HasDerivWithinAt.prodMk hxD ((hxD.pow 2).add hvD)).congr_deriv
    simp [X,q,pow_one,mul_assoc]
  have hrad : X*x'+V*v'=dh/2 := by
    calc
      _ = r*dr*(Real.cos θ^2+Real.sin θ^2) := by rw [hX,hV]; unfold x' v'; ring
      _ = r*dr := by rw [Real.cos_sq_add_sin_sq,mul_one]
      _ = _ := by unfold dr; field_simp
  have htan : X*v'-V*x'=h := by
    calc
      _ = r^2*(Real.cos θ^2+Real.sin θ^2) := by rw [hX,hV]; unfold x' v'; ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq,mul_one,hr2]
  obtain ⟨hF₁,hF₂⟩ := physical_rate_pair e q (hE ▸ hh)
  change X*F.1+V*FV=e*energyRate 2 24 1 T S e q/2 at hF₁
  change X*FV-V*F.1=speed*realEnergy 2 q at hF₂
  let A := speed*x'-F.1
  let B := speed*v'-FV
  have ha : X*A+V*B=0 := by
    calc
      _ = speed*(X*x'+V*v')-(X*F.1+V*FV) := by unfold A B; ring
      _ = 0 := by rw [hrad,hF₁]; unfold dh; field_simp; ring
  have hb : X*B-V*A=0 := by
    calc
      _ = speed*(X*v'-V*x')-(X*FV-V*F.1) := by unfold A B; ring
      _ = 0 := by rw [htan,hF₂,hE]; ring
  have hXV : X^2+V^2=h := hE
  have hA : A=0 := by
    have he : (X^2+V^2)*A=0 := by linear_combination X*ha-V*hb
    rw [hXV] at he
    exact (mul_eq_zero.mp he).resolve_left hh.ne'
  have hB : B=0 := by
    have he : (X^2+V^2)*B=0 := by linear_combination V*ha+X*hb
    rw [hXV] at he
    exact (mul_eq_zero.mp he).resolve_left hh.ne'
  have hscaled : speed • (x',2*X*x'+v')=F := by
    have hxa : speed*x'=F.1 := sub_eq_zero.mp hA
    have hvb : speed*v'=FV := sub_eq_zero.mp hB
    apply Prod.ext
    · exact hxa
    · change speed*(2*X*x'+v')=F.2
      calc
        _ = 2*X*(speed*x')+speed*v' := by ring
        _ = _ := by rw [hxa,hvb]; unfold FV shearSlope X; norm_num
  apply hpath.congr_deriv
  change (x',2*X*x'+v')=speed⁻¹ • F
  rw [← hscaled,inv_smul_smul₀ hspeed.ne']

/-- A full physical-clock flight, including its positive energy and speed
and exclusion of the whole positive-ray section before the endpoint. -/
theorem exists_positivePhysicalTurn {l u : ℝ}
    (hp : ((l:ℂ),(u:ℂ)) ∈ flowDomain) :
    ∃ τ : ℝ, ∃ γ : ℝ → ℝ × ℝ, 0 < τ ∧
      γ 0 = realLaunch 2 (hReal u) ∧
      γ τ = realLaunch 2 (hReal (angularInputReturn l u)) ∧
      IsIntegralCurveOn γ (fun _ => physicalField 2 24 1 T S ((etaQ:ℝ)*l)) (Icc 0 τ) ∧
      (∀ t ∈ Ioo 0 τ, γ t ∉ realLaunch 2 '' Ioi 0) ∧
      ∀ t ∈ Icc 0 τ, 0 < realEnergy 2 (γ t) ∧
        0 < angularK 2 24 1 T S ((etaQ:ℝ)*l) (γ t) := by
  let C := positiveIntervalClock Real.two_pi_pos (continuous_realAngularSpeed hp)
    (fun θ _ => realAngularSpeed_pos hp θ)
  let γ := fun t : ℝ => realAngularPoint l u (C.phase t)
  have hstart : realAngularState l u 0=u := by simp [realAngularState,angularSolution_start hp]
  have hγ0 : γ 0=realLaunch 2 (hReal u) := by
    rw [show γ 0=realAngularPoint l u (C.phase 0) from rfl,C.phase_zero,realAngularPoint,hstart,anglePoint_zero]
  have he : γ C.time=realLaunch 2 (hReal (angularInputReturn l u)) := by
    rw [show γ C.time=realAngularPoint l u (C.phase C.time) from rfl,C.phase_end,realAngularPoint]
    change anglePoint 2 (hReal (angularInputReturn l u)) (2*Real.pi) =
      realLaunch 2 (hReal (angularInputReturn l u))
    simpa using anglePoint_periodic 2 (hReal (angularInputReturn l u)) 0
  refine ⟨C.time,γ,C.time_pos,hγ0,he,?_,?_,?_⟩
  · intro t ht
    have hd := realAngularPoint_equation hp (C.phase_mem ht)
    have hp' := hd.scomp t (C.phase_deriv t ht).hasDerivWithinAt
      (fun _ hs => C.phase_mem hs)
    exact hp'.congr_deriv (smul_inv_smul₀ (realAngularSpeed_pos hp (C.phase t)).ne' _)
  · intro t ht hmem
    obtain ⟨h,hh,hq⟩ := hmem
    have hE := congrArg (realEnergy 2) hq
    have hq' : γ t=anglePoint 2 (hReal (realAngularState l u (C.phase t))) (C.phase t) := rfl
    rw [hq',anglePoint_energy 2 (realAngularEnergy_pos hp _).le,launch_energy 2 hh.le] at hE
    exact anglePoint_no_early_return 2 (realAngularEnergy_pos hp (C.phase t)) (C.phase_mem_open ht)
      (by rw [hE] at hq; exact hq.symm)
  · intro t _
    change 0 < realEnergy 2 (realAngularPoint l u (C.phase t)) ∧ _
    rw [realAngularPoint_energy hp]
    exact ⟨realAngularEnergy_pos hp _, pos_of_mul_pos_right
      (realAngularSpeed_pos hp (C.phase t)) (by norm_num : (0:ℝ) ≤ 2)⟩

/-- The genuine physical first return from every real launch in the open
input disk (and at any real lambda in the specified parameter disk).
Existence is obtained from the constructed angular solution. -/
theorem physical_firstReturn_of_angularFlow {l u : ℝ}
    (hp : ((l:ℂ),(u:ℂ)) ∈ flowDomain) :
    IsEnergyFirstReturn (physicalField 2 24 1 T S) (realLaunch 2)
      (realLaunch 2 '' Ioi 0) (realEnergy 2) ((etaQ:ℝ)*l,hReal u)
      (hReal (angularInputReturn l u)) := by
  obtain ⟨τ,γ,hτ,h0,hend,hsol,havoid,hpos⟩ := exists_positivePhysicalTurn hp
  have hstart : realAngularState l u 0 = u := by simp [realAngularState, angularSolution_start hp]
  have hh : 0 < hReal u := hstart ▸ realAngularEnergy_pos hp 0
  have hh' : 0 < hReal (angularInputReturn l u) := realAngularEnergy_pos hp (2*Real.pi)
  refine ⟨τ,γ,hτ,h0,⟨hReal u,hh,h0.symm⟩,hsol,
    ⟨hReal (angularInputReturn l u),hh',hend.symm⟩,havoid,?_⟩
  rw [hend, launch_energy 2 hh'.le]

theorem actual_fixed_energy_return {u : ℝ} (hu : |u| < initialRadius) :
    shearedReturn 2 24 1 T S (Ioi 0) ((epsilonQ : ℝ),hReal u) =
      hReal (angularInputReturn lambdaStar u) := by
  have h := physical_firstReturn_of_angularFlow (real_fixed_parameters hu)
  rw [perturbation_at_lambdaStar] at h
  exact h.actualEnergyReturn_eq (polynomialField_contDiff _ _ _)

theorem etaQ_positive : 0 < (etaQ:ℝ) := by norm_num [etaQ]

def energyInput (h : ℝ) : ℝ := (h-1)/(etaQ:ℝ)-1/2

theorem energyInput_hReal (u : ℝ) : energyInput (hReal u)=u := by
  unfold energyInput hReal
  field_simp [etaQ_positive.ne']
  ring

theorem hReal_energyInput (h : ℝ) : hReal (energyInput h)=h := by
  unfold energyInput hReal
  field_simp [etaQ_positive.ne']
  ring

theorem hReal_strictMono : StrictMono hReal := by
  intro u v huv
  unfold hReal
  linarith [mul_lt_mul_of_pos_left huv etaQ_positive]

theorem continuous_energyInput : Continuous energyInput := by
  unfold energyInput
  fun_prop

def fixedEnergyReturn (h : ℝ) : ℝ :=
  shearedReturn 2 24 1 T S (Ioi 0) ((epsilonQ:ℝ),h)

/-- The physical Poincare multiplier in the energy coordinate is exactly
the multiplier in the affine u-coordinate. -/
theorem fixedEnergyReturn_hasDerivAt {u : ℝ} (hu : |u| < initialRadius) :
    HasDerivAt fixedEnergyReturn (deriv (angularInputReturn lambdaStar) u) (hReal u) := by
  have hl : |lambdaStar| < lambdaRadius := by
    rw [abs_of_pos lambdaStar_pos]
    exact lambdaStar_lt_radius
  have hI : HasDerivAt energyInput (1/(etaQ:ℝ)) (hReal u) :=
    (((hasDerivAt_id _).sub_const 1).div_const (etaQ:ℝ)).sub_const (1/2)
  have hP := angularInputReturn_hasDerivAt hl hu
  have hP' : HasDerivAt (angularInputReturn lambdaStar)
      (deriv (angularInputReturn lambdaStar) u) (energyInput (hReal u)) := by
    rw [energyInput_hReal]
    exact hP.congr_deriv hP.deriv.symm
  have hd := (((hP'.comp (hReal u) hI).const_add (1/2)).const_mul (etaQ:ℝ)).const_add 1
  have hd' : HasDerivAt (fun h => hReal (angularInputReturn lambdaStar (energyInput h)))
      (deriv (angularInputReturn lambdaStar) u) (hReal u) := by
    apply hd.congr_deriv
    field_simp [etaQ_positive.ne']
  apply hd'.congr_of_eventuallyEq
  have hnear : ∀ᶠ h in 𝓝 (hReal u), |energyInput h| < initialRadius := by
    have hh : |energyInput (hReal u)| < initialRadius := by rw [energyInput_hReal]; exact hu
    exact (continuous_energyInput.abs.continuousAt (x := hReal u)).eventually (gt_mem_nhds hh)
  filter_upwards [hnear] with h hh
  have he := actual_fixed_energy_return hh
  rw [hReal_energyInput] at he
  exact he

theorem fixedEnergyReturn_multiplier {u : ℝ} (hu : |u| ≤ (widthQ:ℝ)) :
    0 < deriv fixedEnergyReturn (hReal u) ∧ deriv fixedEnergyReturn (hReal u) < 1 := by
  rw [(fixedEnergyReturn_hasDerivAt (hu.trans_lt width_lt_initialRadius)).deriv]
  exact angularInputReturn_multiplier hu

theorem actual_fixedReturn_unique :
    ∃ u : ℝ, |u| < (widthQ:ℝ) ∧ fixedEnergyReturn (hReal u)=hReal u ∧
      0 < deriv fixedEnergyReturn (hReal u) ∧ deriv fixedEnergyReturn (hReal u)<1 ∧
      ∀ v : ℝ, |v| ≤ (widthQ:ℝ) → fixedEnergyReturn (hReal v)=hReal v → v=u := by
  obtain ⟨u,hu,hfix,_,_,huniq⟩ := fixed_angularInputReturn_unique
  have he := actual_fixed_energy_return (hu.trans width_lt_initialRadius)
  have hm := fixedEnergyReturn_multiplier hu.le
  refine ⟨u,hu,he.trans (congrArg hReal hfix),hm.1,hm.2,?_⟩
  intro v hv hvfix
  have he' := actual_fixed_energy_return (hv.trans_lt width_lt_initialRadius)
  exact huniq v hv (hReal_strictMono.injective (he'.symm.trans hvfix))

end SingleResidueQuartic.Finite24
