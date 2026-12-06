module

public import SingleResidueQuartic.LowerPolynomialTrace
public import SingleResidueQuartic.LowerMovingWitness
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Residue.Quotient

/-!
# Proposition 3.2 with arbitrary parameter degree

The physical T and S are the energy-substituted coefficient sums. A
constant affine input at each t is used only for restriction identities
on its fiber, never to replace T,S by t-dependent physical polynomials.
Joint analyticity comes from the bounded coefficient sum in
LowerPolynomialTrace. In particular, the derivatives in the convergence
statement are of the actual residue functions on neighborhoods of the
whole compact parameter set, not of frozen coefficients.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open Set Filter Metric Polynomial
open scoped Topology Polynomial ContDiff

/-- Both polynomial inputs have the same bandwidth and parameter cap. -/
structure PolynomialOvalLift (b m e : ℕ) where
  A : PolynomialTrace m e
  B : PolynomialTrace m e

namespace PolynomialOvalLift

variable {b m e : ℕ} (L : PolynomialOvalLift b m e)

/-- The old constant affine lift at t, for comparison on that one fiber. -/
def atParameter (t : ℝ) : OvalLift b m :=
  ⟨L.A.atParameter (t : ℂ), L.B.atParameter (t : ℂ)⟩

def T (η : ℝ) : PlanePolynomial := L.A.lifted b (η : ℂ)

def S (η : ℝ) : PlanePolynomial := L.B.lifted b (η : ℂ)

def numerator (p : ℝ × ℝ) : ℂ[X] := L.A.cleared b (movingParameter p)

def denominator (p : ℝ × ℝ) : ℂ[X] := L.B.cleared b (movingParameter p)

def root (p : ℝ × ℝ) : ℂ := diskRoot (L.numerator p) (L.denominator p)

def mark (p : ℝ × ℝ) : Plane := fiberPoint b (↑(movingRadius p)) (L.root p)

/-- The analytic formula in the cleared coordinate, also defined at η=0. -/
def residue (p : ℝ × ℝ) : ℂ :=
  ↑(movingRadius p) * (L.numerator p).eval (L.root p) /
    (L.denominator p).derivative.eval (L.root p)

/-- The pullback of the actual physical differential T dZ/S to ζ with
Z=√(1+ηt) ζ. In contrast with the extended formula, this uses T and S. -/
def pullback (p : ℝ × ℝ) : ℂ → ℂ :=
  fiberPullback (evalPlane (differentialCoefficient b (L.T p.1) 0))
    (evalPlane (differentialCoefficient b (L.T p.1) 1)) (evalPlane (L.S p.1))
    (fiberPoint b (↑(movingRadius p)))

/-- Residue of the physical one-form on H=1+ηt, in the normalized
coordinate. Its t-derivative is the derivative in Proposition 3.2. -/
def physicalResidue (η t : ℝ) : ℂ :=
  TauCeti.Contour.residue (L.pullback (η,t)) (L.root (η,t))

/-- Residue of the original A(Z,t)dZ/B(Z,t), not a chosen limit. -/
def referenceResidue (t : ℝ) : ℂ :=
  let A := L.A.input (t : ℂ)
  let B := L.B.input (t : ℂ)
  TauCeti.Contour.residue (fun w => A.eval w / B.eval w) (diskRoot A B)

/-- The extended cleared disk is valid exactly when the old disk with
the constant input at this t is valid. No physical pole is assumed. -/
abbrev Valid (p : ℝ × ℝ) : Prop := (L.atParameter p.2).Valid p

theorem degrees (hb : 2 ≤ b) (η : ℝ) :
    (L.T η).totalDegree ≤ 3*b+m/b+2*b*e ∧ (L.S η).totalDegree ≤ 3*b+m/b+2*b*e :=
  ⟨L.A.lifted_degree hb _, L.B.lifted_degree hb _⟩

theorem clearedDegrees (hb : 2 ≤ b) (p : ℝ × ℝ) :
    (L.numerator p).natDegree ≤ 2*m ∧ (L.denominator p).natDegree ≤ 2*m :=
  ⟨L.A.cleared_degree hb _, L.B.cleared_degree hb _⟩

theorem valid_zero (hb : 2 ≤ b) {t : ℝ} {z : ℂ}
    (h : DiskMark (L.A.input (t : ℂ)) (L.B.input (t : ℂ)) z) :
    L.Valid (0,t) := by
  apply (L.atParameter t).valid_zero hb
  simpa [atParameter] using h

/-- The mark is analytic jointly in η and t; disk validity persists
on an open neighborhood. This uses the whole polynomial family, not
analyticity of a constant affine slice. -/
theorem root_analytic_persist (hb : 2 ≤ b) {p : ℝ × ℝ} (h : L.Valid p) :
    AnalyticAt ℝ L.root p ∧ ∀ᶠ q in 𝓝 p, L.Valid q := by
  obtain ⟨han,hgood⟩ := diskRoot_analytic_persist (A := L.A.cleared b) (B := L.B.cleared b)
    (L.A.analyticAt_eval_cleared hb) (L.B.analyticAt_eval_cleared hb) h.disk
  have hp := analyticAt_movingParameter h.positive
  have hv : Continuous movingEnergy := by unfold movingEnergy; fun_prop
  refine ⟨(han.restrictScalars (𝕜 := ℝ)).comp hp, ?_⟩
  filter_upwards [(hp.continuousAt.tendsto.eventually hgood),
    continuousAt_const.eventually_lt (hv.continuousAt (x := p)) h.positive] with q hq hpos
  exact ⟨hpos,hq⟩

theorem analyticAt_residue (hb : 2 ≤ b) {p : ℝ × ℝ} (h : L.Valid p) :
    AnalyticAt ℝ L.residue p := by
  have hp := analyticAt_movingParameter h.positive
  have hg : AnalyticAt ℝ (fun q => (movingParameter q,L.root q)) p :=
    hp.prod (L.root_analytic_persist hb h).1
  have ha := ((L.A.analyticAt_eval_cleared hb _).restrictScalars (𝕜 := ℝ)).comp hg
  have hd := ((analyticAt_polynomial_partial (L.B.analyticAt_eval_cleared hb) _).restrictScalars
    (𝕜 := ℝ)).comp hg
  exact ((analyticAt_fst.comp hp).mul ha).div hd h.disk.simple

theorem analyticAt_mark (hb : 2 ≤ b) {p : ℝ × ℝ} (h : L.Valid p) :
    AnalyticAt ℝ L.mark p := by
  have hr : AnalyticAt ℝ (fun q => (movingRadius q : ℂ)) p :=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_movingRadius h.positive)
  have hz := (L.root_analytic_persist hb h).1
  have hX := (hr.mul (hz.add (hz.inv h.disk.notCenter))).div_const (c := (2:ℂ))
  have hV := (hr.mul (hz.sub (hz.inv h.disk.notCenter))).div_const (c := (2*Complex.I))
  exact hX.prod ((hX.pow b).add hV)

/-- Exact cleared restrictions of the actual T,S. The degree cap is
on the cleared polynomials, not on the physical energy powers. -/
theorem eval_cleared (hb : 2 ≤ b) {p : ℝ × ℝ} (he : p.1 ≠ 0)
    (hp : 0 < movingEnergy p) {z : ℂ} (hz : z ≠ 0) :
    (L.numerator p).eval z = z^m*evalPlane (L.T p.1) (fiberPoint b ↑(movingRadius p) z) ∧
    (L.denominator p).eval z = z^m*evalPlane (L.S p.1) (fiberPoint b ↑(movingRadius p) z) := by
  have hr : (movingRadius p : ℂ)^2 = 1+(p.1 : ℂ)*(p.2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt hp.le
  exact ⟨L.A.eval_cleared hb (by exact_mod_cast he) hr hz,
    L.B.eval_cleared hb (by exact_mod_cast he) hr hz⟩

/-- The actual physical polynomials and the frozen lift agree on this
entire affine fiber, including derivatives along its coordinate. -/
theorem eval_atParameter {p : ℝ × ℝ} (he : p.1 ≠ 0)
    (hp : 0 < movingEnergy p) {z : ℂ} (hz : z ≠ 0) :
    evalPlane (L.T p.1) (fiberPoint b ↑(movingRadius p) z) =
      evalPlane ((L.atParameter p.2).T p.1) (fiberPoint b ↑(movingRadius p) z) ∧
    evalPlane (L.S p.1) (fiberPoint b ↑(movingRadius p) z) =
      evalPlane ((L.atParameter p.2).S p.1) (fiberPoint b ↑(movingRadius p) z) := by
  have hr : (movingRadius p : ℂ)^2 = 1+(p.1 : ℂ)*(p.2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt hp.le
  exact ⟨L.A.eval_lifted (by exact_mod_cast he) hr hz,
    L.B.eval_lifted (by exact_mod_cast he) hr hz⟩

theorem pullback_atParameter {p : ℝ × ℝ} (he : p.1 ≠ 0)
    (hp : 0 < movingEnergy p) {z : ℂ} (hz : z ≠ 0) :
    L.pullback p z = (L.atParameter p.2).pullback p z := by
  obtain ⟨hT,hS⟩ := L.eval_atParameter he hp hz
  simp only [pullback, OvalLift.pullback, fiberPullback, differentialCoefficient, evalPlane, map_mul]
  unfold evalPlane at hT hS
  rw [hT,hS]

theorem pullback_eq (hb : 2 ≤ b) {p : ℝ × ℝ} (he : p.1 ≠ 0)
    (hp : 0 < movingEnergy p) {z : ℂ} (hz : z ≠ 0) :
    L.pullback p z = ↑(movingRadius p)*(L.numerator p).eval z/(L.denominator p).eval z :=
  (L.pullback_atParameter he hp hz).trans ((L.atParameter p.2).pullback_eq hb he hp hz)

/-- The physical determinant V on a fiber is −2iζ times the derivative
of the restriction of S. This is the fiber-tangent identity already
used in LowerFiber.transverse_of_cleared. -/
private theorem denominator_eq_fiber_deriv (b : ℕ) (S : PlanePolynomial)
    {r z : ℂ} (hz : z ≠ 0) :
    evalPlane (polynomialDenominator S (shearedEnergy b)) (fiberPoint b r z) =
      (-2*Complex.I*z) * deriv (fun w => evalPlane S (fiberPoint b r w)) z := by
  rw [(hasDerivAt_evalPlane_curve S (derivative_fiberPoint b r hz)).deriv]
  simp only [polynomialDenominator, evalPlane, map_sub, map_mul]
  field_simp
  ring

/-- Equality of restrictions transfers the actual physical determinant,
not just the derivative of the auxiliary denominator. -/
theorem transverse_atParameter {p : ℝ × ℝ} (he : p.1 ≠ 0)
    (hp : 0 < movingEnergy p) {z : ℂ} (hz : z ≠ 0) :
    evalPlane (polynomialDenominator (L.S p.1) (shearedEnergy b)) (fiberPoint b ↑(movingRadius p) z) =
      evalPlane (polynomialDenominator ((L.atParameter p.2).S p.1) (shearedEnergy b))
        (fiberPoint b ↑(movingRadius p) z) := by
  rw [denominator_eq_fiber_deriv _ _ hz, denominator_eq_fiber_deriv _ _ hz]
  have hev : (fun w => evalPlane (L.S p.1) (fiberPoint b ↑(movingRadius p) w)) =ᶠ[𝓝 z]
      fun w => evalPlane ((L.atParameter p.2).S p.1) (fiberPoint b ↑(movingRadius p) w) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact (L.eval_atParameter he hp hw).2
  rw [hev.deriv_eq]

/-- The literal determinant formula of §3 at the moving root. -/
theorem transverse_formula (hb : 2 ≤ b) {p : ℝ × ℝ} (he : p.1 ≠ 0) (h : L.Valid p) :
    evalPlane (polynomialDenominator (L.S p.1) (shearedEnergy b)) (L.mark p) =
      -2*Complex.I*L.root p/(L.root p)^m * (L.denominator p).derivative.eval (L.root p) := by
  have hr : (movingRadius p : ℂ)^2 = 1+(p.1 : ℂ)*(p.2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt h.positive.le
  let F := L.atParameter p.2
  have hV := (transverse_of_cleared hb F.B.constant F.B.slope
    (η := (p.1 : ℂ)) (by exact_mod_cast he) hr h.disk.notCenter h.disk.zero).2
  exact (L.transverse_atParameter he h.positive h.disk.notCenter).trans hV

/-- The physical conditions on one closed disk, for the same T,S at
every t. The root is in the open disk and off its center by validity.
The order, actual residue, extension at the center, and holomorphy at
every other point concern the physical pullback. -/
structure PhysicalOvalMark (p : ℝ × ℝ) : Prop where
  valid : L.Valid p
  energy : evalPlane (shearedEnergy b) (L.mark p) = (movingEnergy p : ℂ)
  coordinate : evalPlane (shearedCoordinate b) (L.mark p) = (movingRadius p : ℂ)*L.root p
  zero : evalPlane (L.S p.1) (L.mark p) = 0
  transverse : evalPlane (polynomialDenominator (L.S p.1) (shearedEnergy b)) (L.mark p) ≠ 0
  residue : TauCeti.Contour.residue (L.pullback p) (L.root p) = L.residue p
  genuine : TauCeti.Contour.residue (L.pullback p) (L.root p) ≠ 0
  regularCoordinate : deriv (fiberPoint b (↑(movingRadius p))) (L.root p) ≠ 0
  numerator_ne_zero : evalPlane (L.T p.1) (L.mark p) ≠ 0
  order : meromorphicOrderAt (L.pullback p) (L.root p) = -1
  center : ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ z ≠ 0, L.pullback p z = f z
  analyticElsewhere : ∀ z ≠ 0, ‖z‖ ≤ 1 → z ≠ L.root p → AnalyticAt ℂ (L.pullback p) z
  real_no_zero : ∀ x y : ℝ, x^2+(y-x^b)^2=movingEnergy p →
    evalPlane (L.S p.1) ((x : ℂ),(y : ℂ)) ≠ 0
  unique : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 →
    evalPlane (L.S p.1) (fiberPoint b ↑(movingRadius p) z) = 0 → z = L.root p

theorem physicalOvalMark (hb : 2 ≤ b) {p : ℝ × ℝ} (he : p.1 ≠ 0) (h : L.Valid p) :
    L.PhysicalOvalMark p := by
  let F := L.atParameter p.2
  have hf : F.PhysicalOvalMark p := F.physicalOvalMark hb he h
  have hz := h.disk.notCenter
  have hT : evalPlane (L.T p.1) (L.mark p) = evalPlane (F.T p.1) (F.mark p) :=
    (L.eval_atParameter he h.positive hz).1
  have hS : evalPlane (L.S p.1) (L.mark p) = evalPlane (F.S p.1) (F.mark p) :=
    (L.eval_atParameter he h.positive hz).2
  have hV : evalPlane (polynomialDenominator (L.S p.1) (shearedEnergy b)) (L.mark p) =
      evalPlane (polynomialDenominator (F.S p.1) (shearedEnergy b)) (F.mark p) :=
    L.transverse_atParameter he h.positive hz
  have hpull (z : ℂ) (hz : z ≠ 0) : L.pullback p z = F.pullback p z :=
    L.pullback_atParameter he h.positive hz
  have hgerm (z : ℂ) (hz : z ≠ 0) : L.pullback p =ᶠ[𝓝 z] F.pullback p := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact hpull w hw
  have hpunct : L.pullback p =ᶠ[𝓝[≠] L.root p] F.pullback p :=
    (hgerm _ hz).filter_mono nhdsWithin_le_nhds
  have hres : TauCeti.Contour.residue (L.pullback p) (L.root p) = L.residue p :=
    (TauCeti.Contour.residue_congr_nhdsNE hpunct).trans hf.residue
  refine ⟨h,hf.energy,(fiberPoint_coordinates b _ hz).2,hS.trans hf.zero,
    hV ▸ hf.transverse,hres, hres ▸ hf.genuine,hf.regularCoordinate,
    hT ▸ hf.numerator_ne_zero, (meromorphicOrderAt_congr hpunct).trans hf.order,?_,?_,?_,?_⟩
  · obtain ⟨f,ha,heq⟩ := hf.center
    exact ⟨f,ha,fun z hz => (hpull z hz).trans (heq z hz)⟩
  · intro z hz hdisk hn
    exact (hf.analyticElsewhere z hz hdisk hn).congr (hgerm z hz).symm
  · intro x y hE
    have hR : 0 < movingRadius p := Real.sqrt_pos.mpr h.positive
    obtain ⟨z,hz,hpoint⟩ := realOval_param b hR (hE.trans (Real.sq_sqrt h.positive.le).symm)
    have hzn : z ≠ 0 := by intro h0; simp [h0] at hz
    rw [← hpoint,(L.eval_atParameter he h.positive hzn).2,hpoint]
    exact hf.real_no_zero x y hE
  · intro z hz hdisk hzero
    exact hf.unique z hz hdisk ((L.eval_atParameter he h.positive hz).2.symm.trans hzero)

/-- The mark lies strictly inside the physical Z-disk and is not its
puncture. Here the radius is √h, not the reference radius 1. -/
theorem PhysicalOvalMark.coordinate_bounds {p : ℝ × ℝ} (h : L.PhysicalOvalMark p) :
    0 < ‖evalPlane (shearedCoordinate b) (L.mark p)‖ ∧
      ‖evalPlane (shearedCoordinate b) (L.mark p)‖ < movingRadius p := by
  have hr : 0 < movingRadius p := Real.sqrt_pos.mpr h.valid.positive
  rw [h.coordinate,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact ⟨mul_pos hr (norm_pos_iff.mpr h.valid.disk.notCenter),
    (mul_lt_mul_of_pos_left h.valid.disk.inside hr).trans_eq (mul_one _)⟩

/-- No additional denominator zero anywhere on the affine physical
energy fiber in the closed Z-disk. The inverse parametrization ensures
that the normalized-coordinate exclusion is exhaustive. -/
theorem PhysicalOvalMark.unique_physical {p : ℝ × ℝ} (h : L.PhysicalOvalMark p) {w : Plane}
    (hE : evalPlane (shearedEnergy b) w = (movingEnergy p : ℂ))
    (hZ : ‖evalPlane (shearedCoordinate b) w‖ ≤ movingRadius p)
    (hS : evalPlane (L.S p.1) w = 0) :
    w = L.mark p := by
  have hr : 0 < movingRadius p := Real.sqrt_pos.mpr h.valid.positive
  have hrC : (movingRadius p : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hE' : evalPlane (shearedEnergy b) w = (movingRadius p : ℂ)^2 := by
    rw [← Complex.ofReal_pow,show (movingRadius p)^2 = movingEnergy p from Real.sq_sqrt h.valid.positive.le]
    exact hE
  let z := evalPlane (shearedCoordinate b) w / (movingRadius p : ℂ)
  obtain ⟨hz,hpoint⟩ := fiberPoint_inverse b hrC hE'
  change z ≠ 0 at hz
  change fiberPoint b (movingRadius p : ℂ) z = w at hpoint
  have hnorm : ‖z‖ ≤ 1 := by
    dsimp only [z]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_le_iff₀ hr,one_mul]
    exact hZ
  have heq := h.unique z hz hnorm (by rwa [hpoint])
  exact hpoint.symm.trans (congrArg (fiberPoint b (movingRadius p : ℂ)) heq)

/-- The canonical reference residue is that at any mark supplied by the
hypotheses (which is unique). -/
theorem referenceResidue_at_mark {t : ℝ} {z : ℂ}
    (h : DiskMark (L.A.input (t : ℂ)) (L.B.input (t : ℂ)) z) :
    L.referenceResidue t = TauCeti.Contour.residue
      (fun w => (L.A.input (t : ℂ)).eval w / (L.B.input (t : ℂ)).eval w) z := by
  rw [referenceResidue,diskRoot_eq h]

theorem referenceResidue_eq (hb : 2 ≤ b) {t : ℝ} (h : L.Valid (0,t)) :
    L.referenceResidue t = L.residue (0,t) := by
  have hA : L.numerator (0,t) = L.A.input (t : ℂ) := by
    rw [numerator,movingParameter_zero,L.A.cleared_one hb]
  have hB : L.denominator (0,t) = L.B.input (t : ℂ) := by
    rw [denominator,movingParameter_zero,L.B.cleared_one hb]
  have hd : DiskMark (L.A.input (t : ℂ)) (L.B.input (t : ℂ)) (L.root (0,t)) := by
    rw [← hA,← hB]
    exact h.disk
  rw [L.referenceResidue_at_mark hd]
  have hf : DiskMark ((L.atParameter t).A.input (t : ℂ)) ((L.atParameter t).B.input (t : ℂ))
      (L.root (0,t)) := by simpa [atParameter] using hd
  change _ = (L.atParameter t).residue (0,t)
  simpa only [atParameter,PolynomialTrace.atParameter_input] using
    ((L.atParameter t).residue_zero_eq hb hf).symm

/-- Equality on an actual open neighborhood, needed for ordinary input
derivatives even at endpoints of the compact set. -/
theorem referenceResidue_germ (hb : 2 ≤ b) {t : ℝ} (h : L.Valid (0,t)) :
    L.referenceResidue =ᶠ[𝓝 t] fun u => L.residue (0,u) := by
  have hc : ContinuousAt (fun u : ℝ => ((0:ℝ),u)) t := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc.tendsto.eventually (L.root_analytic_persist hb h).2] with u hu
  exact L.referenceResidue_eq hb hu

theorem physicalResidue_germ (hb : 2 ≤ b) {η t : ℝ} (he : η ≠ 0) (h : L.Valid (η,t)) :
    L.physicalResidue η =ᶠ[𝓝 t] fun u => L.residue (η,u) := by
  have hc : ContinuousAt (fun u : ℝ => (η,u)) t := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc.tendsto.eventually (L.root_analytic_persist hb h).2] with u hu
  exact (L.physicalOvalMark hb he hu).residue

theorem analyticAt_referenceResidue (hb : 2 ≤ b) {t : ℝ} (h : L.Valid (0,t)) :
    AnalyticAt ℝ L.referenceResidue t :=
  ((L.analyticAt_residue hb h).comp (f := fun u : ℝ => ((0:ℝ),u))
    (analyticAt_const.prod analyticAt_id)).congr (L.referenceResidue_germ hb h).symm

theorem analyticAt_physicalResidue (hb : 2 ≤ b) {η t : ℝ} (he : η ≠ 0) (h : L.Valid (η,t)) :
    AnalyticAt ℝ (L.physicalResidue η) t :=
  ((L.analyticAt_residue hb h).comp (f := fun u : ℝ => (η,u))
    (analyticAt_const.prod analyticAt_id)).congr (L.physicalResidue_germ hb he h).symm

/-- One common neighborhood of η=0 for the entire compact set, and
uniform convergence of the extended residue and its ordinary derivative.
Uses the same compact-slice argument as OvalLift.compact_transfer. -/
theorem compact_transfer (hb : 2 ≤ b) {J : Set ℝ} (hJ : IsCompact J)
    (h : ∀ t ∈ J, L.Valid (0,t)) :
    (∀ᶠ η : ℝ in 𝓝 0, ∀ t ∈ J, L.Valid (η,t)) ∧
    TendstoUniformlyOn (fun η t => L.residue (η,t)) (fun t => L.residue (0,t)) (𝓝 0) J ∧
    TendstoUniformlyOn (fun η => deriv (fun t => L.residue (η,t)))
      (deriv (fun t => L.residue (0,t))) (𝓝 0) J := by
  have ha (t : ℝ) (ht : t ∈ J) := L.analyticAt_residue hb (h t ht)
  exact ⟨hJ.eventually_forall_of_forall_eventually (fun t ht => (L.root_analytic_persist hb (h t ht)).2),
    uniform_slice (f := L.residue) hJ (fun t ht => (ha t ht).continuousAt),
    uniform_input_deriv (f := L.residue) hJ (fun t ht => (ha t ht).contDiffAt)⟩

/-- The full conclusions of the transfer, for the concrete physical
polynomials. The compact-set quantifiers include both interval endpoints.
The two uniform limits are for actual residues, not the extended formula. -/
structure TransferOn (J : Set ℝ) : Prop where
  degrees : ∀ η : ℝ, (L.T η).totalDegree ≤ 3*b+m/b+2*b*e ∧
    (L.S η).totalDegree ≤ 3*b+m/b+2*b*e
  reference_analytic : AnalyticOnNhd ℝ L.referenceResidue J
  physical : ∃ δ : ℝ, 0 < δ ∧ ∀ η ∈ Ioo 0 δ, ∀ t ∈ J,
    L.PhysicalOvalMark (η,t) ∧ AnalyticAt ℝ (fun u => L.mark (η,u)) t ∧
      AnalyticAt ℝ (L.physicalResidue η) t
  residue_uniform : TendstoUniformlyOn L.physicalResidue L.referenceResidue (𝓝[>] 0) J
  derivative_uniform : TendstoUniformlyOn (fun η => deriv (L.physicalResidue η))
    (deriv L.referenceResidue) (𝓝[>] 0) J

/-- Compact transfer for all polynomial inputs, with derivatives of the
actual residues obtained from neighborhood equality. -/
theorem transfer (hb : 2 ≤ b) {J : Set ℝ} (hJ : IsCompact J)
    (h : ∀ t ∈ J, ∃ z, DiskMark (L.A.input (t : ℂ)) (L.B.input (t : ℂ)) z) :
    L.TransferOn J := by
  have hbase (t : ℝ) (ht : t ∈ J) : L.Valid (0,t) := by
    obtain ⟨z,hz⟩ := h t ht
    exact L.valid_zero hb hz
  obtain ⟨hvalid,huniform,hderiv⟩ := L.compact_transfer hb hJ hbase
  obtain ⟨δ,hδ,hall⟩ := eventually_nhds_iff_ball.mp hvalid
  have hgood (η : ℝ) (hη : η ∈ Ioo 0 δ) (t : ℝ) (ht : t ∈ J) : L.Valid (η,t) := by
    apply hall η _ t ht
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hη.1]
    exact hη.2
  refine ⟨L.degrees hb, fun t ht => L.analyticAt_referenceResidue hb (hbase t ht),
    ⟨δ,hδ,?_⟩,?_,?_⟩
  · intro η hη t ht
    have hv := hgood η hη t ht
    exact ⟨L.physicalOvalMark hb hη.1.ne' hv,
      (L.analyticAt_mark hb hv).comp (f := fun u : ℝ => (η,u)) (analyticAt_const.prod analyticAt_id),
      L.analyticAt_physicalResidue hb hη.1.ne' hv⟩
  · have hu : TendstoUniformlyOn (fun η t => L.residue (η,t)) (fun t => L.residue (0,t))
        (𝓝[>] 0) J := fun u hu => (huniform u hu).filter_mono nhdsWithin_le_nhds
    apply (hu.congr_right (fun t ht => (L.referenceResidue_germ hb (hbase t ht)).self_of_nhds.symm)).congr
    filter_upwards [hvalid.filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η from self_mem_nhdsWithin)] with η hv hp t ht
    exact (L.physicalResidue_germ hb hp.ne' (hv t ht)).self_of_nhds.symm
  · have hd : TendstoUniformlyOn (fun η => deriv (fun t => L.residue (η,t)))
        (deriv (fun t => L.residue (0,t))) (𝓝[>] 0) J :=
      fun u hu => (hderiv u hu).filter_mono nhdsWithin_le_nhds
    apply (hd.congr_right (fun t ht => (L.referenceResidue_germ hb (hbase t ht)).deriv_eq.symm)).congr
    filter_upwards [hvalid.filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η from self_mem_nhdsWithin)] with η hv hp t ht
    exact (L.physicalResidue_germ hb hp.ne' (hv t ht)).deriv_eq.symm

end PolynomialOvalLift

/-- Proposition 3.2, literally for arbitrary bivariate inputs with
separate degree bounds. An arbitrary compact set is allowed, in
particular the entire compact parameter interval J of the paper. -/
theorem polynomial_moving_oval_transfer {b m e : ℕ} (hb : 2 ≤ b)
    (A B : Polynomial (ℂ[X]))
    (hAe : A.natDegree ≤ e) (hBe : B.natDegree ≤ e)
    (hAm : ∀ j, (A.coeff j).natDegree ≤ 2*m)
    (hBm : ∀ j, (B.coeff j).natDegree ≤ 2*m)
    {J : Set ℝ} (hJ : IsCompact J)
    (h : ∀ t ∈ J, ∃ z, DiskMark (A.eval (C (t : ℂ))) (B.eval (C (t : ℂ))) z) :
    let L : PolynomialOvalLift b m e := ⟨⟨A,hAe,hAm⟩,⟨B,hBe,hBm⟩⟩
    L.TransferOn J :=
  (⟨⟨A,hAe,hAm⟩,⟨B,hBe,hBm⟩⟩ : PolynomialOvalLift b m e).transfer hb hJ h

end SingleResidueQuartic.Lower
