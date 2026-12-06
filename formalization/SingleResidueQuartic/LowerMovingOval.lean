module

public import SingleResidueQuartic.LowerFiber
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Analytic.Inverse

/-!
# Moving-oval transfer for affine polynomial inputs (Proposition 3.2, e=1)

All actual physical polynomials here are obtained by the construction
of LowerTraceLift followed by the energy substitution. The joint family
is extended to η=0 by its cleared polynomial formula; the physical
polynomial with η⁻¹ is used only when η≠0.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open Filter Set Metric Polynomial
open scoped Topology Polynomial ContDiff

/-- A circle input of Z-degree ≤2m, affine in a single common parameter. -/
structure AffineTrace (m : ℕ) where
  constant : ℂ[X]
  slope : ℂ[X]
  constant_degree : constant.natDegree ≤ 2*m
  slope_degree : slope.natDegree ≤ 2*m

def AffineTrace.input {m : ℕ} (A : AffineTrace m) (t : ℂ) : ℂ[X] := A.constant+C t*A.slope

def AffineTrace.lifted {m : ℕ} (A : AffineTrace m) (b : ℕ) (η : ℂ) : PlanePolynomial :=
  liftedAffine b m η A.constant A.slope

def AffineTrace.cleared {m : ℕ} (A : AffineTrace m) (b : ℕ) (q : ℂ × ℂ) : ℂ[X] :=
  clearedAffine b m A.constant A.slope q

theorem AffineTrace.cleared_one {b m : ℕ} (hb : 2 ≤ b) (A : AffineTrace m) (t : ℂ) :
    A.cleared b (1,t) = A.input t :=
  clearedAffine_one hb A.constant_degree A.slope_degree t

theorem AffineTrace.analyticAt_eval_cleared {m : ℕ} (A : AffineTrace m) (b : ℕ) (q : (ℂ × ℂ) × ℂ) :
    AnalyticAt ℂ (fun v : (ℂ × ℂ) × ℂ => (A.cleared b v.1).eval v.2) q :=
  analyticAt_eval_clearedAffine b m A.constant A.slope q

/-- Recover the actual two coefficients of an affine polynomial family
from t=0 and t=1; this does not require a choice of new pencil. -/
def AffineTrace.ofFamily {m : ℕ} (p : ℂ → ℂ[X]) (hp : ∀ t, (p t).natDegree ≤ 2*m) :
    AffineTrace m :=
  ⟨p 0, p 1-p 0, hp 0, by simpa using natDegree_sub_le_of_le (hp 1) (hp 0)⟩

theorem AffineTrace.ofFamily_input {m : ℕ} {p : ℂ → ℂ[X]} (hp : ∀ t, (p t).natDegree ≤ 2*m)
    (h : ∃ p₀ p₁ : ℂ[X], ∀ t, p t=p₀+C t*p₁) (t : ℂ) :
    (AffineTrace.ofFamily p hp).input t = p t := by
  obtain ⟨p₀,p₁,hp'⟩ := h
  simp only [AffineTrace.ofFamily, AffineTrace.input, hp', C_0, C_1, zero_mul, add_zero, one_mul]
  ring

/-- Common energy h=1+ηt and its real positive radius, analytically
extended around the reference slice η=0. -/
def movingEnergy (p : ℝ × ℝ) : ℝ := 1+p.1*p.2

def movingRadius (p : ℝ × ℝ) : ℝ := Real.sqrt (movingEnergy p)

def movingParameter (p : ℝ × ℝ) : ℂ × ℂ := (↑(movingRadius p), ↑p.2)

theorem analyticAt_movingRadius {p : ℝ × ℝ} (hp : 0 < movingEnergy p) :
    AnalyticAt ℝ movingRadius p := by
  have h : AnalyticAt ℝ movingEnergy p := analyticAt_const.add (analyticAt_fst.mul analyticAt_snd)
  have hl : AnalyticAt ℝ (fun q => Real.log (movingEnergy q)) p := (analyticAt_log hp).comp h
  have H : AnalyticAt ℝ (fun q => Real.exp (Real.log (movingEnergy q)*(1/2))) p :=
    (hl.mul analyticAt_const).rexp'
  apply H.congr
  filter_upwards [continuousAt_const.eventually_lt h.continuousAt hp] with q hq
  rw [movingRadius, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq]

theorem analyticAt_movingParameter {p : ℝ × ℝ} (hp : 0 < movingEnergy p) :
    AnalyticAt ℝ movingParameter p :=
  ((Complex.ofRealCLM.analyticAt _).comp (analyticAt_movingRadius hp)).prod
    ((Complex.ofRealCLM.analyticAt _).comp analyticAt_snd)

@[simp] theorem movingParameter_zero (t : ℝ) : movingParameter (0,t) = (1,(t : ℂ)) := by
  simp [movingParameter,movingRadius,movingEnergy]

/-- The actual pair of inputs with a shared bandwidth and a shared
physical shear. -/
structure OvalLift (b m : ℕ) where
  A : AffineTrace m
  B : AffineTrace m

namespace OvalLift

variable {b m : ℕ} (L : OvalLift b m)

def T (η : ℝ) : PlanePolynomial := L.A.lifted b (η : ℂ)

def S (η : ℝ) : PlanePolynomial := L.B.lifted b (η : ℂ)

def numerator (p : ℝ × ℝ) : ℂ[X] := L.A.cleared b (movingParameter p)

def denominator (p : ℝ × ℝ) : ℂ[X] := L.B.cleared b (movingParameter p)

def root (p : ℝ × ℝ) : ℂ := diskRoot (L.numerator p) (L.denominator p)

/-- The physical point, not a root in an auxiliary plane. -/
def mark (p : ℝ × ℝ) : Plane := fiberPoint b (↑(movingRadius p)) (L.root p)

def residue (p : ℝ × ℝ) : ℂ :=
  ↑(movingRadius p) * (L.numerator p).eval (L.root p) /
    (L.denominator p).derivative.eval (L.root p)

def pullback (p : ℝ × ℝ) : ℂ → ℂ :=
  fiberPullback (evalPlane (differentialCoefficient b (L.T p.1) 0))
    (evalPlane (differentialCoefficient b (L.T p.1) 1)) (evalPlane (L.S p.1))
    (fiberPoint b (↑(movingRadius p)))

/-- Good parameters of the extended family, including the reference
slice where the physical polynomial is not used. -/
structure Valid (p : ℝ × ℝ) : Prop where
  positive : 0 < movingEnergy p
  disk : DiskMark (L.numerator p) (L.denominator p) (L.root p)

theorem degrees (hb : 2 ≤ b) (η : ℝ) :
    (L.T η).totalDegree ≤ 3*b+m/b+2*b ∧ (L.S η).totalDegree ≤ 3*b+m/b+2*b :=
  ⟨liftedAffine_degree hb m _ _ _, liftedAffine_degree hb m _ _ _⟩

theorem clearedDegrees (hb : 2 ≤ b) (p : ℝ × ℝ) :
    (L.numerator p).natDegree ≤ 2*m ∧ (L.denominator p).natDegree ≤ 2*m :=
  ⟨clearedAffine_degree hb m _ _ _, clearedAffine_degree hb m _ _ _⟩

theorem valid_zero (hb : 2 ≤ b) {t : ℝ} {z : ℂ}
    (h : DiskMark (L.A.input (t : ℂ)) (L.B.input (t : ℂ)) z) :
    L.Valid (0,t) := by
  have hA : L.numerator (0,t) = L.A.input (t : ℂ) := by
    rw [numerator,movingParameter_zero,L.A.cleared_one hb]
  have hB : L.denominator (0,t) = L.B.input (t : ℂ) := by
    rw [denominator,movingParameter_zero,L.B.cleared_one hb]
  refine ⟨by simp [movingEnergy], ?_⟩
  unfold root
  rw [hA,hB]
  exact diskRoot_spec h

theorem root_analytic_persist {p : ℝ × ℝ} (h : L.Valid p) :
    AnalyticAt ℝ L.root p ∧ ∀ᶠ q in 𝓝 p, L.Valid q := by
  obtain ⟨han,hgood⟩ := diskRoot_analytic_persist (A := L.A.cleared b) (B := L.B.cleared b)
    (L.A.analyticAt_eval_cleared b) (L.B.analyticAt_eval_cleared b) h.disk
  have hp := analyticAt_movingParameter h.positive
  have hv : Continuous (movingEnergy) := by unfold movingEnergy; fun_prop
  refine ⟨(han.restrictScalars (𝕜 := ℝ)).comp hp, ?_⟩
  filter_upwards [(hp.continuousAt.tendsto.eventually hgood),
    continuousAt_const.eventually_lt (hv.continuousAt (x := p)) h.positive] with q hq hpos
  exact ⟨hpos,hq⟩

theorem analyticAt_residue {p : ℝ × ℝ} (h : L.Valid p) : AnalyticAt ℝ L.residue p := by
  have hp := analyticAt_movingParameter h.positive
  have hg : AnalyticAt ℝ (fun q => (movingParameter q,L.root q)) p :=
    hp.prod (L.root_analytic_persist h).1
  have ha := ((L.A.analyticAt_eval_cleared b _).restrictScalars (𝕜 := ℝ)).comp hg
  have hd := ((analyticAt_polynomial_partial (L.B.analyticAt_eval_cleared b) _).restrictScalars (𝕜 := ℝ)).comp hg
  exact ((analyticAt_fst.comp hp).mul ha).div hd h.disk.simple

theorem analyticAt_mark {p : ℝ × ℝ} (h : L.Valid p) : AnalyticAt ℝ L.mark p := by
  have hr : AnalyticAt ℝ (fun q => (movingRadius q : ℂ)) p :=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_movingRadius h.positive)
  have hz := (L.root_analytic_persist h).1
  have hX := (hr.mul (hz.add (hz.inv h.disk.notCenter))).div_const (c := (2:ℂ))
  have hV := (hr.mul (hz.sub (hz.inv h.disk.notCenter))).div_const (c := (2*Complex.I))
  exact hX.prod ((hX.pow b).add hV)

theorem residue_ne_zero {p : ℝ × ℝ} (h : L.Valid p) : L.residue p ≠ 0 := by
  have hr : (movingRadius p : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr h.positive).ne'
  exact div_ne_zero (mul_ne_zero hr h.disk.numerator_ne_zero) h.disk.simple

/-- At nonzero η these are the actual restrictions of the physical T,S,
with the reference input restored exactly at η=0 by cleared_one. -/
theorem eval_cleared (hb : 2 ≤ b) {p : ℝ × ℝ} (he : p.1 ≠ 0)
    (hp : 0 < movingEnergy p) {z : ℂ} (hz : z ≠ 0) :
    (L.numerator p).eval z = z^m*evalPlane (L.T p.1) (fiberPoint b ↑(movingRadius p) z) ∧
    (L.denominator p).eval z = z^m*evalPlane (L.S p.1) (fiberPoint b ↑(movingRadius p) z) := by
  have hr : (movingRadius p : ℂ)^2 = 1+(p.1 : ℂ)*(p.2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt hp.le
  exact ⟨eval_clearedAffine hb _ _ (by exact_mod_cast he) hr hz,
    eval_clearedAffine hb _ _ (by exact_mod_cast he) hr hz⟩

theorem pullback_eq (hb : 2 ≤ b) {p : ℝ × ℝ} (he : p.1 ≠ 0)
    (hp : 0 < movingEnergy p) {z : ℂ} (hz : z ≠ 0) :
    L.pullback p z = ↑(movingRadius p)*(L.numerator p).eval z/(L.denominator p).eval z := by
  have hr : (movingRadius p : ℂ)^2 = 1+(p.1 : ℂ)*(p.2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt hp.le
  exact fiberPullback_lifted hb _ _ _ _ (by exact_mod_cast he) hr hz

/-- Physical marked point, transversality, genuine simple pole,
removable puncture, and the actual residue of the pulled-back form. -/
theorem physical_mark (hb : 2 ≤ b) {p : ℝ × ℝ} (h : L.Valid p) (he : p.1 ≠ 0) :
    evalPlane (shearedEnergy b) (L.mark p) = (movingEnergy p : ℂ) ∧
    evalPlane (L.S p.1) (L.mark p) = 0 ∧
    evalPlane (polynomialDenominator (L.S p.1) (shearedEnergy b)) (L.mark p) ≠ 0 ∧
    TauCeti.Contour.residue (L.pullback p) (L.root p) = L.residue p ∧
    meromorphicOrderAt (L.pullback p) (L.root p) = -1 ∧
    (∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ z ≠ 0, L.pullback p z = f z) := by
  have hz := h.disk.notCenter
  have hr : (movingRadius p : ℂ)^2 = 1+(p.1 : ℂ)*(p.2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt h.positive.le
  have hR : (movingRadius p : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr h.positive).ne'
  obtain ⟨hs,hV⟩ := transverse_of_cleared hb L.B.constant L.B.slope
    (r := (movingRadius p : ℂ)) (t := (p.2 : ℂ)) (z := L.root p) (η := (p.1 : ℂ))
    (by exact_mod_cast he) hr hz h.disk.zero
  have htrans : evalPlane (polynomialDenominator (L.S p.1) (shearedEnergy b)) (L.mark p) ≠ 0 := by
    rw [show evalPlane (polynomialDenominator (L.S p.1) (shearedEnergy b)) (L.mark p) = _ from hV]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hz)
      (pow_ne_zero _ hz)) h.disk.simple
  let a := fun z => (movingRadius p : ℂ)*(L.numerator p).eval z
  let d := fun z => (L.denominator p).eval z
  have ha (z : ℂ) : AnalyticAt ℂ a z :=
    analyticAt_const.mul (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) _ _ (Set.mem_univ _))
  have hd (z : ℂ) : AnalyticAt ℂ d z :=
    AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) _ _ (Set.mem_univ _)
  have hden : deriv d (L.root p) ≠ 0 := by
    rw [show deriv d (L.root p) = (L.denominator p).derivative.eval (L.root p) from
      ((L.denominator p).hasDerivAt _).deriv]
    exact h.disk.simple
  have hev : L.pullback p =ᶠ[𝓝 (L.root p)] fun z => a z/d z := by
    filter_upwards [isOpen_ne.mem_nhds hz] with z hzn
    exact L.pullback_eq hb he h.positive hzn
  have hev' : L.pullback p =ᶠ[𝓝[≠] (L.root p)] fun z => a z/d z := hev.filter_mono nhdsWithin_le_nhds
  refine ⟨?_, hs,htrans, ?_, ?_, ⟨fun z => a z/d z,
    (ha 0).div (hd 0) h.disk.center_ne_zero,fun z hzn => L.pullback_eq hb he h.positive hzn⟩⟩
  · change evalPlane (shearedEnergy b) (fiberPoint b _ _) = _
    rw [(fiberPoint_coordinates b _ hz).1, hr]
    simp [movingEnergy]
  · rw [TauCeti.Contour.residue_congr_nhdsNE hev',
      TauCeti.Contour.residue_div_of_zero_deriv_ne_zero (ha _) (hd _) h.disk.zero hden]
    exact congrArg (fun w => a (L.root p)/w) ((L.denominator p).hasDerivAt _).deriv
  · rw [meromorphicOrderAt_congr hev']
    exact TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one (ha _)
      (mul_ne_zero hR h.disk.numerator_ne_zero) (hd _) h.disk.zero hden

/-- No denominator zero on the actual real oval, and the unique root
on the punctured closed complex disk is exactly the selected mark. -/
theorem physical_separation (hb : 2 ≤ b) {p : ℝ × ℝ} (h : L.Valid p) (he : p.1 ≠ 0) :
    (∀ x y : ℝ, x^2+(y-x^b)^2=movingEnergy p →
      evalPlane (L.S p.1) ((x : ℂ),(y : ℂ)) ≠ 0) ∧
    (∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 →
      evalPlane (L.S p.1) (fiberPoint b ↑(movingRadius p) z) = 0 → z = L.root p) := by
  have unique (z : ℂ) (hz : z ≠ 0) (hzn : ‖z‖ ≤ 1)
      (hS : evalPlane (L.S p.1) (fiberPoint b ↑(movingRadius p) z) = 0) : z = L.root p :=
    h.disk.unique z hzn (by rw [(L.eval_cleared hb he h.positive hz).2, hS, mul_zero])
  refine ⟨?_,unique⟩
  intro x y hh hs
  have hR : 0 < movingRadius p := Real.sqrt_pos.mpr h.positive
  have heq : x^2+(y-x^b)^2=(movingRadius p)^2 :=
    hh.trans (Real.sq_sqrt h.positive.le).symm
  obtain ⟨z,hz,hpoint⟩ := realOval_param b hR heq
  have hn : z ≠ 0 := by intro e; simp [e] at hz
  rw [← hpoint] at hs
  exact h.disk.inside.ne ((unique z hn hz.le hs) ▸ hz)

/-- Away from the mark and the removable puncture, the actual one-form
is holomorphic on the entire closed disk. -/
theorem analyticAt_pullback_off_mark (hb : 2 ≤ b) {p : ℝ × ℝ} (h : L.Valid p)
    (he : p.1 ≠ 0) {z : ℂ} (hz : z ≠ 0) (hdisk : ‖z‖ ≤ 1) (hn : z ≠ L.root p) :
    AnalyticAt ℂ (L.pullback p) z := by
  have hB : (L.denominator p).eval z ≠ 0 := fun hzero => hn (h.disk.unique z hdisk hzero)
  have ha : AnalyticAt ℂ (fun w => (movingRadius p : ℂ)*(L.numerator p).eval w) z :=
    analyticAt_const.mul (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) _ _ (Set.mem_univ _))
  have hd : AnalyticAt ℂ (fun w => (L.denominator p).eval w) z :=
    AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) _ _ (Set.mem_univ _)
  apply (ha.div hd hB).congr
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  exact (L.pullback_eq hb he h.positive hw).symm

/-- Joint analyticity gives compact-uniform residue and first-derivative
convergence, and one threshold for all marked disks on the compact set. -/
theorem compact_transfer {J : Set ℝ} (hJ : IsCompact J) (h : ∀ t ∈ J, L.Valid (0,t)) :
    (∀ᶠ η : ℝ in 𝓝 0, ∀ t ∈ J, L.Valid (η,t)) ∧
    TendstoUniformlyOn (fun η t => L.residue (η,t)) (fun t => L.residue (0,t)) (𝓝 0) J ∧
    TendstoUniformlyOn (fun η => deriv (fun t => L.residue (η,t)))
      (deriv (fun t => L.residue (0,t))) (𝓝 0) J := by
  have ha (t : ℝ) (ht : t ∈ J) := L.analyticAt_residue (h t ht)
  exact ⟨hJ.eventually_forall_of_forall_eventually (fun t ht => (L.root_analytic_persist (h t ht)).2),
    uniform_slice (f := L.residue) hJ (fun t ht => (ha t ht).continuousAt),
    uniform_input_deriv (f := L.residue) hJ (fun t ht => (ha t ht).contDiffAt)⟩

/-- One Rouché inequality for *all* reference fibers in the compact
interval and all boundary points, without any t-dependent threshold. -/
theorem compact_rouche {J : Set ℝ} (hJ : IsCompact J) (h : ∀ t ∈ J, L.Valid (0,t)) :
    ∀ᶠ η : ℝ in 𝓝 0, ∀ t ∈ J, ∀ z ∈ sphere (0 : ℂ) 1,
      ‖(L.denominator (0,t)).eval z - (L.denominator (η,t)).eval z‖ <
        ‖(L.denominator (0,t)).eval z‖ := by
  have H : ∀ᶠ η : ℝ in 𝓝 0, ∀ tz ∈ J ×ˢ sphere (0 : ℂ) 1,
      ‖(L.denominator (0,tz.1)).eval tz.2 - (L.denominator (η,tz.1)).eval tz.2‖ <
        ‖(L.denominator (0,tz.1)).eval tz.2‖ := by
    apply (hJ.prod (isCompact_sphere (0 : ℂ) 1)).eventually_forall_of_forall_eventually
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    let q : ℝ × (ℝ × ℂ) := (0,t,z)
    have hproj : AnalyticAt ℝ (fun u : ℝ × (ℝ × ℂ) => (u.1,u.2.1)) q :=
      analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
    have hp : AnalyticAt ℝ (fun u : ℝ × (ℝ × ℂ) => movingParameter (u.1,u.2.1)) q :=
      (analyticAt_movingParameter (p := (q.1,q.2.1)) (h t ht).positive).comp (f := fun u : ℝ × (ℝ × ℂ) => (u.1,u.2.1)) hproj
    have hg := (L.B.analyticAt_eval_cleared b (movingParameter (q.1,q.2.1),q.2.2)).restrictScalars (𝕜 := ℝ)
    have hf : ContinuousAt (fun u : ℝ × (ℝ × ℂ) => (L.denominator (u.1,u.2.1)).eval u.2.2) q := by
      exact (hg.comp (f := fun u : ℝ × (ℝ × ℂ) => (movingParameter (u.1,u.2.1),u.2.2))
        (hp.prod (analyticAt_snd.comp analyticAt_snd))).continuousAt
    have hbase : ContinuousAt (fun u : ℝ × (ℝ × ℂ) => (L.denominator (0,u.2.1)).eval u.2.2) q := by
      have H : ContinuousAt (fun u : ℝ × (ℝ × ℂ) => ((0:ℝ),u.2)) q :=
        continuousAt_const.prodMk continuousAt_snd
      have hf' : ContinuousAt (fun u : ℝ × (ℝ × ℂ) => (L.denominator (u.1,u.2.1)).eval u.2.2) (0,q.2) := hf
      exact hf'.comp (f := fun u : ℝ × (ℝ × ℂ) => ((0:ℝ),u.2)) (x := q) H
    exact (hbase.sub hf).norm.eventually_lt hbase.norm
      (by simpa only [q,Pi.sub_apply,sub_self,norm_zero] using norm_pos_iff.mpr ((h t ht).disk.boundary_ne_zero hz))
  exact H.mono fun η hη t ht z hz => hη (t,z) ⟨ht,hz⟩

end OvalLift

/-- Simultaneous continuation of any finite family of *real* simple zeros.
The branch functions are chosen jointly and retain their ordinary
input derivatives. No first-return interpretation is asserted here. -/
theorem finite_simple_zeros_persist {ι : Type*} [Fintype ι] {F : ℝ × ℝ → ℝ} {J : Set ℝ}
    {v : ι → ℝ} (hinj : Function.Injective v)
    (ha : ∀ i, AnalyticAt ℝ F (0,v i))
    (hz : ∀ i, v i ∈ interior J ∧ F (0,v i)=0 ∧ deriv (fun t => F (0,t)) (v i) ≠ 0) :
    ∃ g : ι → ℝ → ℝ, (∀ i, g i 0=v i ∧ AnalyticAt ℝ (g i) 0) ∧
      ∀ᶠ η : ℝ in 𝓝 0, Function.Injective (fun i => g i η) ∧
        ∀ i, g i η ∈ interior J ∧ F (η,g i η)=0 ∧ deriv (fun t => F (η,t)) (g i η) ≠ 0 := by
  have branch (i : ι) : ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0=v i ∧
      ∀ᶠ η in 𝓝 0, F (η,g η)=0 := by
    obtain ⟨g,hga,hgv,hgz,_⟩ := (ha i).exists_analyticAt_eventually_eq_zero_iff (hz i).2.1 (hz i).2.2
    exact ⟨g,hga,hgv,hgz⟩
  choose g hga hgv hgz using branch
  refine ⟨g,fun i => ⟨hgv i,hga i⟩,?_⟩
  have hgood (i : ι) : ∀ᶠ η : ℝ in 𝓝 0,
      g i η ∈ interior J ∧ F (η,g i η)=0 ∧ deriv (fun t => F (η,t)) (g i η) ≠ 0 := by
    have hcont : Tendsto (fun η => (η,g i η)) (𝓝 0) (𝓝 (0,v i)) := by
      rw [← show g i 0=v i from hgv i]
      exact (continuousAt_id.prodMk (hga i).continuousAt).tendsto
    have hinside : ∀ᶠ η in 𝓝 0, g i η ∈ interior J := by
      apply (hga i).continuousAt.tendsto
      rw [show g i 0=v i from hgv i]
      exact isOpen_interior.mem_nhds (hz i).1
    exact hinside.and ((hgz i).and (hcont.eventually
      ((continuousAt_input_deriv ((ha i).contDiffAt)).eventually_ne (hz i).2.2)))
  have hsep (i j : ι) : ∀ᶠ η : ℝ in 𝓝 0, i ≠ j → g i η ≠ g j η := by
    by_cases h : i=j
    · exact .of_forall fun _ hn => (hn h).elim
    · have hd : g i 0 ≠ g j 0 := by
        rw [show g i 0=v i from hgv i, show g j 0=v j from hgv j]
        exact hinj.ne h
      have hn := ((hga i).continuousAt.sub (hga j).continuousAt).eventually_ne (sub_ne_zero.mpr hd)
      exact hn.mono (fun _ h _ => sub_ne_zero.mp h)
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hsep i)),eventually_all.mpr hgood]
    with η hsep hgood
  exact ⟨fun i j he => by_contra (fun hn => hsep i j hn he),hgood⟩

end SingleResidueQuartic.Lower
