module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FunProp

/-!
# One moving residue and the quartic return bound

Haibo Lu, *Quartic growth for first variations given by one moving residue*,
Theorem 1.2, supporting results in §§2–5 and the separate example in §6.

Read the two growth statements after the return definitions. The lower
witness near the end fixes all data before the perturbation. Its index
counts simple zeros, then distinct nested periodic images. The degree-24
example and the full formula for the residue conclude the statement.
-/

open Set Filter
open scoped Topology Polynomial

@[expose] public noncomputable section

/- The following residue definition is reproduced from Tau Ceti, Analysis/
Contour/Residue/Basic.lean, aa3cfad1274c06cff25f2b58848498b3c3f68d0f.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Author Chris Birkbeck. Apache-2.0. Target 53 repeats its formula. -/
namespace TauCeti.Contour
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
/-- Laurent coefficient of order −1, obtained from the Taylor series after removing the pole. The default is zero. -/
noncomputable def residue (f : ℂ → E) (z₀ : ℂ) : E :=
  haveI : Decidable (CompleteSpace E ∧ MeromorphicAt f z₀ ∧ meromorphicOrderAt f z₀ < 0) :=
    Classical.propDecidable _
  if h : CompleteSpace E ∧ MeromorphicAt f z₀ ∧ meromorphicOrderAt f z₀ < 0 then
    ((-1 - (meromorphicOrderAt f z₀).untop₀).toNat.factorial : ℂ)⁻¹ •
      iteratedDeriv (-1 - (meromorphicOrderAt f z₀).untop₀).toNat
        ((meromorphicOrderAt_ne_top_iff h.2.1).1 h.2.2.ne_top).choose z₀
  else 0
end TauCeti.Contour
namespace SingleResidueQuartic
/-- The two index and numeral instances have fixed names across the proof modules. -/
scoped instance (priority := high) two_ne_zero : NeZero 2 := inferInstance
scoped instance (priority := high) two_at_least_two : Nat.AtLeastTwo 2 := inferInstance
/-! ## Definition 1.1 and the two counts -/

section
open MvPolynomial
/-- Complexified physical plane. -/ abbrev Plane := ℂ × ℂ
/-- Complex polynomials in X and Y. -/ abbrev PlanePolynomial := MvPolynomial (Fin 2) ℂ
/-- X and Y as the two entries indexed by Fin 2. -/ def planeCoordinates : Plane →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.fst ℂ ℂ ℂ)
    (fun _ => ContinuousLinearMap.snd ℂ ℂ ℂ))
/-- Evaluate a physical polynomial at a complex point. -/ def evalPlane (F : PlanePolynomial) (z : Plane) : ℂ := eval (planeCoordinates z) F
/-- Evaluate the numerator form on the tangent (Hᵧ, −Hₓ). -/ def polynomialNumerator (P Q H : PlanePolynomial) : PlanePolynomial :=
  P * pderiv 1 H - Q * pderiv 0 H
/-- Evaluate dS on that tangent. Nonvanishing expresses transversality. -/
def polynomialDenominator (S H : PlanePolynomial) : PlanePolynomial :=
  pderiv 0 S * pderiv 1 H - pderiv 1 S * pderiv 0 H
/-- Conjugate the coefficients, leaving the variables fixed. -/ def conjugatePolynomial (F : PlanePolynomial) : PlanePolynomial :=
  MvPolynomial.map (starRingEnd ℂ) F
/-- Absorb the fixed complex weight into the numerator. -/ def normalizedNumerator (μ : ℂ) (P Q H : PlanePolynomial) : PlanePolynomial :=
  C μ * polynomialNumerator P Q H
/-- Real part of the quotient minus the chosen real level. -/ def realResidueLevel (U V : PlanePolynomial) (c : ℝ) (q : Plane) : ℝ :=
  (evalPlane U q / evalPlane V q).re - c
/-- Polynomials in the two real physical coordinates. -/ abbrev RealPlanePolynomial := MvPolynomial (Fin 2) ℝ
/-- Real polynomial evaluation in coordinate order. -/ def evalRealPlane (P : RealPlanePolynomial) (x : ℝ × ℝ) : ℝ :=
  eval ![x.1, x.2] P
/-- Evaluate the two components of the parameterized field. -/
def polynomialField (P Q : ℝ → RealPlanePolynomial) (e : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (evalRealPlane (P e) x, evalRealPlane (Q e) x)
end
/-- Real value of the real-coefficient energy on the real plane. -/ def polynomialEnergy (H : PlanePolynomial) (x : ℝ × ℝ) : ℝ :=
  (evalPlane H ((x.1 : ℂ), (x.2 : ℂ))).re
/-- A nonsingular unperturbed solution returning first at its positive period and staying on its energy level. -/
structure ReferenceEnergyOrbit (V : (ℝ × ℝ) → ℝ × ℝ) (energy : (ℝ × ℝ) → ℝ)
    (point : ℝ × ℝ) (h : ℝ) where
  period : ℝ
  path : ℝ → ℝ × ℝ
  period_pos : 0 < period
  solves : IsIntegralCurve path (fun _ => V)
  start : path 0 = point
  closed : path period = point
  level : ∀ t ∈ Icc 0 period, energy (path t) = h
  no_early_return : ∀ t ∈ Ioo 0 period, path t ≠ point
  nonsingular : V point ≠ 0
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- An actual integral curve from the launch to the first positive section hit with the stated final energy. -/
def IsEnergyFirstReturn (V : ℝ → E → E) (launch : ℝ → E) (sectionSet : Set E)
    (energy : E → ℝ) (q : ℝ × ℝ) (r : ℝ) : Prop :=
  ∃ (T : ℝ) (path : ℝ → E), 0 < T ∧ path 0 = launch q.2 ∧ path 0 ∈ sectionSet ∧
    IsIntegralCurveOn path (fun _ => V q.1) (Icc 0 T) ∧ path T ∈ sectionSet ∧
    (∀ t ∈ Ioo 0 T, path t ∉ sectionSet) ∧ energy (path T) = r
/-- Energy at that hit, with zero off the return domain. Uniform existence on the counting interval is compared below. -/
def actualEnergyReturn (V : ℝ → E → E) (launch : ℝ → E) (S : Set E)
    (energy : E → ℝ) (q : ℝ × ℝ) : ℝ :=
  open Classical in
  if h : ∃ r, IsEnergyFirstReturn V launch S energy q r then h.choose else 0

/-- One analytic flight segment solving the ODE, with no intermediate section hit. -/
structure ActualTurnAt (V : ℝ → E → E) (launch : ℝ → E) (S : Set E)
    (φ : (ℝ × ℝ) × ℝ → E) (q : ℝ × ℝ) (T : ℝ) : Prop where
  positive : 0 < T
  initial : φ (q,0) = launch q.2
  starts : φ (q,0) ∈ S
  ends : φ (q,T) ∈ S
  avoids : ∀ t ∈ Ioo 0 T, φ (q,t) ∉ S
  solves : IsIntegralCurveOn (fun t => φ (q,t)) (fun _ => V q.1) (Icc 0 T)
  regular : ∀ t ∈ Icc 0 T, AnalyticAt ℝ φ (q,t)
end
/-- Perturbation derivative of the energy displacement at zero. -/ def firstVariation (ret : ℝ × ℝ → ℝ) (h : ℝ) : ℝ :=
  deriv (fun e => ret (e, h) - h) 0

/-- Polynomial family with an analytic energy section and reference orbits, positive-length closed counting interval inside J and a nontrivial exact representation on J. -/
structure ResidueReturnFamily (D : ℕ) where
  fieldX : ℝ → RealPlanePolynomial
  fieldY : ℝ → RealPlanePolynomial
  fieldX_degree : ∀ e, (fieldX e).totalDegree ≤ D
  fieldY_degree : ∀ e, (fieldY e).totalDegree ≤ D
  fieldX_analytic : ∀ m, AnalyticAt ℝ (fun e => (fieldX e).coeff m) 0
  fieldY_analytic : ∀ m, AnalyticAt ℝ (fun e => (fieldY e).coeff m) 0
  launch : ℝ → ℝ × ℝ
  sectionLabels : Set ℝ
  section_open : IsOpen sectionLabels
  launch_analytic : AnalyticOnNhd ℝ launch sectionLabels
  left : ℝ
  right : ℝ
  interval_pos : left < right
  J : Set ℝ
  J_open : IsOpen J
  J_connected : IsPreconnected J
  interval_subset : Icc left right ⊆ J
  J_section : J ⊆ sectionLabels
  P : PlanePolynomial
  Q : PlanePolynomial
  S : PlanePolynomial
  H : PlanePolynomial
  P_degree : P.totalDegree ≤ D
  Q_degree : Q.totalDegree ≤ D
  S_degree : S.totalDegree ≤ D
  H_degree : H.totalDegree ≤ D + 1
  H_real : conjugatePolynomial H = H
  launch_energy : ∀ h ∈ sectionLabels, polynomialEnergy H (launch h) = h
  orbit : ∀ h ∈ sectionLabels,
    ReferenceEnergyOrbit (polynomialField fieldX fieldY 0) (polynomialEnergy H) (launch h) h
  μ : ℂ
  μ_ne_zero : μ ≠ 0
  c : ℝ
  z : ℝ → Plane
  u : ℝ → ℝ
  z_analytic : AnalyticOnNhd ℝ z J
  u_analytic : AnalyticOnNhd ℝ u J
  u_pos : ∀ h ∈ J, 0 < u h
  mark : ∀ h ∈ J, evalPlane S (z h) = 0 ∧ evalPlane H (z h) = (h : ℂ) ∧
    evalPlane (polynomialDenominator S H) (z h) ≠ 0
  representation : EqOn (firstVariation (actualEnergyReturn (polynomialField fieldX fieldY)
    launch (launch '' sectionLabels) (polynomialEnergy H)))
    (fun h => u h * realResidueLevel (normalizedNumerator μ P Q H) (polynomialDenominator S H) c (z h)) J
  variation_ne_zero : ∃ h ∈ J, firstVariation (actualEnergyReturn (polynomialField fieldX fieldY)
    launch (launch '' sectionLabels) (polynomialEnergy H)) h ≠ 0
namespace ResidueReturnFamily
variable {D : ℕ} (F : ResidueReturnFamily D)
/-- Closed counting interval including both endpoints. -/ def interval : Set ℝ := Icc F.left F.right
/-- Family of vector fields in physical coordinates. -/ def field : ℝ → (ℝ × ℝ) → ℝ × ℝ := polynomialField F.fieldX F.fieldY
/-- Image of all section labels. -/ def sectionSet : Set (ℝ × ℝ) := F.launch '' F.sectionLabels
/-- Actual first-return energy for this family. -/
def ret : ℝ × ℝ → ℝ := actualEnergyReturn F.field F.launch F.sectionSet (polynomialEnergy F.H)
/-- Its first variation. -/ def variation : ℝ → ℝ := firstVariation F.ret
/-- Nonzero unweighted residue throughout J. Dropping just this condition allows removable marks. -/ def Genuine : Prop := ∀ h ∈ F.J,
  evalPlane (polynomialNumerator F.P F.Q F.H) (F.z h) /
    evalPlane (polynomialDenominator F.S F.H) (F.z h) ≠ 0
end ResidueReturnFamily
attribute [local instance high] NormedField.toNormedSpace in
/-- Sum of analytic orders at the zeros on K. Finiteness is part of the zero bound. -/ def zeroOrderCount (M : ℝ → ℝ) (K : Set ℝ) : ℕ :=
  ∑ᶠ h ∈ {h ∈ K | M h = 0}, analyticOrderNatAt M h
/-- Right limsup as the perturbation decreases to zero of the extended cardinality of distinct fixed labels. -/
def fixedPointLimsup (ret : ℝ × ℝ → ℝ) (K : Set ℝ) : ℕ∞ :=
  limsup (fun e : ℝ => {h ∈ K | ret (e, h) = h}.encard) (𝓝[>] 0)
/-- Supremum of per-family right limsups. -/ def fixedPointSup {D : ℕ} {ι : Type*} (F : ι → ResidueReturnFamily D) : ℕ∞ :=
  ⨆ i, fixedPointLimsup (F i).ret (F i).interval
/-- Supremum of per-family zero counts with multiplicity. -/ def zeroOrderSup {D : ℕ} {ι : Type*} (F : ι → ResidueReturnFamily D) : ℕ∞ :=
  ⨆ i, (zeroOrderCount (F i).variation (F i).interval : ℕ∞)
namespace Lower

/-- Theorem 1.2 for the genuine class. The finite upper bound makes conversion to a natural number exact. -/
theorem genuine_quartic_growth {D : ℕ} (hD : 448≤D) :
    let F := fun x : {F : ResidueReturnFamily D // F.Genuine} => x.val
    let C := fixedPointSup F
    let Z := zeroOrderSup F
    (1/(2048*28^4:ℝ))*(D:ℝ)^4≤(C.toNat:ℝ) ∧ C≤Z ∧ Z≤((4*D^3*(D+1):ℕ):ℕ∞) := by sorry

/-- Theorem 1.2 with removable marks admitted in both suprema. -/
theorem relaxed_quartic_growth {D : ℕ} (hD : 448≤D) :
    let F := (id : ResidueReturnFamily D → ResidueReturnFamily D)
    let C := fixedPointSup F
    let Z := zeroOrderSup F
    (1/(2048*28^4:ℝ))*(D:ℝ)^4≤(C.toNat:ℝ) ∧ C≤Z ∧ Z≤((4*D^3*(D+1):ℕ):ℕ∞) := by sorry
end Lower
namespace ResidueReturnFamily
variable {D : ℕ} (F : ResidueReturnFamily D)
/-- Each family has one positive threshold for actual returns on the closed interval and a finite distinct fixed-point bound. -/
theorem exists_small_actualReturn_count : ∃ δ : ℝ, 0 < δ ∧ ∀ e ∈ Ioo 0 δ,
    (∀ h ∈ F.interval, IsEnergyFirstReturn F.field F.launch F.sectionSet (polynomialEnergy F.H)
      (e, h) (F.ret (e, h))) ∧
    {h ∈ F.interval | F.ret (e, h) = h}.Finite ∧
    {h ∈ F.interval | F.ret (e, h) = h}.ncard ≤ zeroOrderCount F.variation F.interval := by sorry
/-- Its zeros are finite and their total order satisfies the physical degree bound. -/
theorem zeroOrders_le_four_degree_bound : {h ∈ F.interval | F.variation h = 0}.Finite ∧
    zeroOrderCount F.variation F.interval ≤ 4 * D ^ 3 * (D + 1) := by sorry
end ResidueReturnFamily
/-- The same comparison holds over any common indexing of the families. -/
theorem fixedPointSup_le_zeroOrderSup {D : ℕ} {ι : Type*} (F : ι → ResidueReturnFamily D) :
    fixedPointSup F ≤ zeroOrderSup F := by sorry
/-- The upper bound also applies to every restriction of the data. -/
theorem zeroOrderSup_le_four_degree_bound {D : ℕ} {ι : Type*} (F : ι → ResidueReturnFamily D) :
    zeroOrderSup F ≤ ((4 * D ^ 3 * (D + 1) : ℕ) : ℕ∞) := by sorry

/-! ## The fiber residue and both clauses of Proposition 2.1 -/
/-- Pull back (P dX + Q dY)/S along a complex parametrization. -/ def fiberPullback (P Q S : Plane → ℂ) (γ : ℂ → Plane) (w : ℂ) : ℂ :=
  (P (γ w) * (deriv γ w).1 + Q (γ w) * (deriv γ w).2) / S (γ w)
/-- A transverse mark admits a fiber chart in which U/V is the actual residue. -/
theorem exists_marked_polynomial_fiber_residue {P Q S H : PlanePolynomial} {z : Plane}
    (hS : evalPlane S z = 0) (hV : evalPlane (polynomialDenominator S H) z ≠ 0) :
    ∃ γ : ℂ → Plane, γ 0 = z ∧ AnalyticAt ℂ γ 0 ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), evalPlane S (γ w) = w ∧ evalPlane H (γ w) = evalPlane H z) ∧
      TauCeti.Contour.residue (fiberPullback (evalPlane P) (evalPlane Q) (evalPlane S) γ) 0 =
        evalPlane (polynomialNumerator P Q H) z / evalPlane (polynomialDenominator S H) z := by sorry
/-- The tested level is independent of the regular analytic chart. -/
theorem realResidueLevel_eq_marked_fiber_residue {P Q S H : PlanePolynomial}
    {γ : ℂ → Plane} {b : ℂ} (μ : ℂ) (c : ℝ)
    (hγ : AnalyticAt ℂ γ b) (hγ' : deriv γ b ≠ 0) (hS : evalPlane S (γ b) = 0)
    (hlevel : (evalPlane H ∘ γ) =ᶠ[𝓝 b] fun _ => evalPlane H (γ b))
    (hV : evalPlane (polynomialDenominator S H) (γ b) ≠ 0) :
    realResidueLevel (normalizedNumerator μ P Q H) (polynomialDenominator S H) c (γ b) =
      (μ * TauCeti.Contour.residue (fiberPullback (evalPlane P) (evalPlane Q) (evalPlane S) γ) b).re - c := by sorry
/-- Degree cap r for the two tangent evaluations. At a transverse mark p and k are positive. -/
def residueDegreeBudget (P Q S H : PlanePolynomial) : ℕ :=
  max (max P.totalDegree Q.totalDegree + (H.totalDegree - 1))
    ((S.totalDegree - 1) + (H.totalDegree - 1))

/-- Transversality excludes constant S and constant H. -/
theorem totalDegree_pos_of_transverse {S H : PlanePolynomial} {w : Plane}
    (hV : evalPlane (polynomialDenominator S H) w ≠ 0) :
    0 < S.totalDegree ∧ 0 < H.totalDegree := by sorry
section
variable {P Q S H : PlanePolynomial} {μ : ℂ} {c : ℝ}
  {z : ℝ → Plane} {u M : ℝ → ℝ} {J : Set ℝ}
  (hH : conjugatePolynomial H = H) (hJ : IsOpen J) (hJconn : IsPreconnected J)
  (hz : AnalyticOnNhd ℝ z J) (hu : AnalyticOnNhd ℝ u J) (hupos : ∀ t ∈ J, 0 < u t)
  (hmark : ∀ t : ℝ, t ∈ J → evalPlane S (z t) = 0 ∧ evalPlane H (z t) = (t : ℂ) ∧
    evalPlane (polynomialDenominator S H) (z t) ≠ 0)
  (hM : Set.EqOn M (fun t => u t *
    realResidueLevel (normalizedNumerator μ P Q H) (polynomialDenominator S H) c (z t)) J)
  (hMne : ∃ t ∈ J, M t ≠ 0)
include hH hJ hJconn hz hu hupos hmark hM hMne

/-- Finiteness and the 2p²kr order bound on every subset, including all of J. -/
theorem real_zeroOrder_sum_le_residue_degree_product (K : Set ℝ) (hK : K ⊆ J) :
    {t ∈ K | M t = 0}.Finite ∧
      (∑ᶠ t ∈ {t ∈ K | M t = 0}, analyticOrderNatAt M t) ≤
        2 * S.totalDegree ^ 2 * H.totalDegree * residueDegreeBudget P Q S H := by sorry
end

/-- The same bound for strict endpoint sign changes with disjoint interiors. -/
theorem signChanging_subinterval_count_le_residue_degree_product
    {P Q S H : PlanePolynomial} {μ : ℂ} {c : ℝ}
    {z : ℝ → Plane} {u M : ℝ → ℝ} {J I : Set ℝ}
    (hH : conjugatePolynomial H = H) (hJ : IsOpen J) (hJconn : IsPreconnected J)
    (hz : AnalyticOnNhd ℝ z J) (hu : AnalyticOnNhd ℝ u J) (hupos : ∀ t ∈ J, 0 < u t)
    (hmark : ∀ t : ℝ, t ∈ J → evalPlane S (z t) = 0 ∧ evalPlane H (z t) = (t : ℂ) ∧
      evalPlane (polynomialDenominator S H) (z t) ≠ 0)
    (hM : Set.EqOn M (fun t => u t *
      realResidueLevel (normalizedNumerator μ P Q H) (polynomialDenominator S H) c (z t)) J)
    (hMne : ∃ t ∈ J, M t ≠ 0) (hI : I ⊆ J)
    {ι : Type*} (a c' : ι → ℝ) (hab : ∀ i, a i ≤ c' i)
    (hsub : ∀ i, Icc (a i) (c' i) ⊆ I)
    (hdis : Pairwise (fun i j => Disjoint (Ioo (a i) (c' i)) (Ioo (a j) (c' j))))
    (hsign : ∀ i, (M (a i) < 0 ∧ 0 < M (c' i)) ∨ (0 < M (a i) ∧ M (c' i) < 0)) :
    Finite ι ∧ Nat.card ι ≤
      2 * S.totalDegree ^ 2 * H.totalDegree * residueDegreeBudget P Q S H := by sorry
namespace ResidueReturnFamily
variable {D : ℕ} (F : ResidueReturnFamily D)
/-- The mark stays real in both coordinates on J. -/ def RealMarking : Prop := ∀ h ∈ F.J, star (F.z h) = F.z h
/-- Real marks give the smaller total order bound 2pr. -/
theorem zeroOrders_le_diagonal_bound (hreal : F.RealMarking) :
    {h ∈ F.interval | F.variation h = 0}.Finite ∧
      zeroOrderCount F.variation F.interval ≤ 2 * F.S.totalDegree * residueDegreeBudget F.P F.Q F.S F.H := by sorry
/-- In particular the order bound on the diagonal is at most 4D². -/
theorem zeroOrders_le_four_square_bound (hreal : F.RealMarking) :
    {h ∈ F.interval | F.variation h = 0}.Finite ∧ zeroOrderCount F.variation F.interval ≤ 4 * D ^ 2 := by sorry
/-- The same 2pr bound holds for the right limsup of actual fixed-point counts. -/
theorem fixedPointLimsup_le_diagonal_bound (hreal : F.RealMarking) :
    fixedPointLimsup F.ret F.interval ≤
      ((2 * F.S.totalDegree * residueDegreeBudget F.P F.Q F.S F.H : ℕ) : ℕ∞) := by sorry
end ResidueReturnFamily
namespace Lower

/-! ## Physical coordinates, Lemma 3.1 and the trace lift -/

section
open MvPolynomial
/-- Flattened vertical coordinate v. -/ def shear (b : ℕ) : PlanePolynomial := X 1 - X 0 ^ b
/-- Hamiltonian X² + v². -/ def shearedEnergy (b : ℕ) : PlanePolynomial := X 0 ^ 2 + shear b ^ 2
/-- Complex coordinate X + i v. -/ def shearedCoordinate (b : ℕ) : PlanePolynomial := X 0 + C Complex.I * shear b
/-- Substitute (H−1)/η into an affine polynomial. -/
def affineEnergySubstitution (b : ℕ) (η : ℂ) (L₀ L₁ : PlanePolynomial) : PlanePolynomial :=
  L₀ + C η⁻¹ * (shearedEnergy b - 1) * L₁
/-- Take imaginary parts coefficientwise. -/ def imaginaryPolynomial (F : PlanePolynomial) : PlanePolynomial :=
  C (1 / (2 * Complex.I)) * (F - conjugatePolynomial F)
/-- Coefficient of T dZ in physical coordinates. -/ def differentialCoefficient (b : ℕ) (T : PlanePolynomial) (i : Fin 2) : PlanePolynomial :=
  T * pderiv i (shearedCoordinate b)
/-- Coefficient of S times its conjugate times dH. -/ def baseCoefficient (b : ℕ) (S : PlanePolynomial) (i : Fin 2) : PlanePolynomial :=
  S * conjugatePolynomial S * pderiv i (shearedEnergy b)
/-- Coefficient of the first perturbing form before subtraction. -/
def perturbCoefficient (b : ℕ) (μ : ℂ) (T S : PlanePolynomial) (i : Fin 2) : PlanePolynomial :=
  imaginaryPolynomial (C μ * T * conjugatePolynomial S * pderiv i (shearedCoordinate b))
/-- Base form minus ε times its perturbation. -/
def unpaddedCoefficient (b : ℕ) (μ ε : ℂ) (T S : PlanePolynomial) (i : Fin 2) : PlanePolynomial :=
  baseCoefficient b S i - C ε * perturbCoefficient b μ T S i
/-- Add ε² X^D dX to ensure exact degree. -/
def paddedCoefficients (b D : ℕ) (μ ε : ℂ) (T S : PlanePolynomial) : PlanePolynomial × PlanePolynomial :=
  (unpaddedCoefficient b μ ε T S 0 + C (ε^2) * X 0^D, unpaddedCoefficient b μ ε T S 1)
/-- Change coordinates by substituting Y = X^b + v. -/ def flatten (b : ℕ) : PlanePolynomial →+* PlanePolynomial :=
  eval₂Hom C (Fin.cases (X 0) (fun _ => X 0 ^ b + X 1))
/-- Reduce a horizontal power with H = 1 while controlling physical degree. -/ def liftPower (b : ℕ) (j : ℕ) : PlanePolynomial :=
  if 2 ≤ b ∧ 2*b ≤ j then
    C 2 * X 1 * liftPower b (j-b) - X 1^2 * liftPower b (j-2*b) -
      liftPower b (j-2*b+2) + liftPower b (j-2*b)
  else X 0^j
termination_by j
decreasing_by all_goals omega
/-- Apply this reduction to the first k+1 coefficients. -/ def liftHorizontal (b k : ℕ) (p : Polynomial ℂ) : PlanePolynomial :=
  ∑ j ∈ Finset.range (k+1), C (p.coeff j) * liftPower b j
/-- The two polynomials f,g for (X + c v)^k = f + v g on the unit fiber. -/ def splitPower (c : ℂ) : ℕ → Polynomial ℂ × Polynomial ℂ
  | 0 => (1, 0)
  | k+1 => let (f,g) := splitPower c k
           (Polynomial.X*f + Polynomial.C c*(1-Polynomial.X^2)*g,
            Polynomial.X*g + Polynomial.C c*f)
/-- Lift a single such power to the physical plane. -/ def liftCirclePower (b : ℕ) (c : ℂ) (k : ℕ) : PlanePolynomial :=
  if k=0 then 1 else
    liftHorizontal b k (splitPower c k).1 +
      shear b * liftHorizontal b (k-1) (splitPower c k).2
/-- Lift the Laurent monomial of exponent j−m. -/ def shiftedBasis (b m j : ℕ) : PlanePolynomial :=
  if m ≤ j then liftCirclePower b Complex.I (j-m)
  else liftCirclePower b (-Complex.I) (m-j)
/-- Coefficientwise lift of p(Z)/Z^m on the unit fiber. -/ def shiftedLift (b m : ℕ) (p : Polynomial ℂ) : PlanePolynomial :=
  ∑ j ∈ Finset.range (2*m+1), C (p.coeff j)*shiftedBasis b m j
/-- Exact Laurent trace for a polynomial of degree at most twice the bandwidth. -/
theorem eval_shiftedLift_div {b m : ℕ} (hb : 2 ≤ b) {p : Polynomial ℂ}
    (hp : p.natDegree ≤ 2*m) {x y : ℂ} (h : x^2+(y-x^b)^2=1) :
    let z := x+Complex.I*(y-x^b)
    evalPlane (shiftedLift b m p) (x,y) = p.eval z / z^m := by sorry
/-- The lift is additive. -/
theorem shiftedLift_add (b m : ℕ) (p q : Polynomial ℂ) :
    shiftedLift b m (p+q) = shiftedLift b m p + shiftedLift b m q := by sorry
/-- The lift commutes with complex scalar multiplication. -/
theorem shiftedLift_C_mul (b m : ℕ) (t : ℂ) (p : Polynomial ℂ) :
    shiftedLift b m (Polynomial.C t*p) = C t*shiftedLift b m p := by sorry
/-- Physical total degree is at most 3b + ⌊m/b⌋. -/
theorem shiftedLift_degree {b : ℕ} (hb : 2 ≤ b) (m : ℕ) (p : Polynomial ℂ) :
    (shiftedLift b m p).totalDegree ≤ 3*b+m/b := by sorry
/-- Refined physical degree bound of Lemma 3.1. -/
theorem shiftedLift_degree_sharp {b m : ℕ} (hb : 2 ≤ b) (p : Polynomial ℂ) :
    (shiftedLift b m p).totalDegree ≤ 2*b-2 + max (m/b) (b+(m-1)/b) := by sorry
/-- Degree after flattening is at most the bandwidth. -/
theorem shiftedLift_flatDegree {b : ℕ} (hb : 2 ≤ b) (m : ℕ) (p : Polynomial ℂ) :
    (flatten b (shiftedLift b m p)).totalDegree ≤ m := by sorry
/-- One polynomial in X,Y,ε over the rationals, quadratic or lower in ε. -/
def RationalQuadraticFamily (F : ℝ → RealPlanePolynomial) : Prop :=
    ∃ P Q R : MvPolynomial (Fin 2) ℚ, ∀ e : ℝ,
      F e=map (Rat.castHom ℝ) P+C e*map (Rat.castHom ℝ) Q+C (e^2)*map (Rat.castHom ℝ) R
end

open Polynomial
/-- Horizontal coordinate of the fiber at Z = r z. -/ def flatX (r z : ℂ) : ℂ := r*(z+z⁻¹)/2
/-- Flattened vertical coordinate of the same point. -/ def flatV (r z : ℂ) : ℂ := r*(z-z⁻¹)/(2*Complex.I)
/-- Physical parametrization of the fiber in the punctured z-plane. -/ def fiberPoint (b : ℕ) (r z : ℂ) : Plane :=
  (flatX r z, flatX r z ^ b + flatV r z)
/-- Cleared horizontal coordinate divided by the radius. -/ def xNumerator : ℂ[X] := C (1/2) * (X^2+1)
/-- Cleared vertical coordinate divided by the radius. -/ def vNumerator : ℂ[X] := C (1/(2*Complex.I)) * (X^2-1)
/-- Restrict one flat monomial and clear by z^m, before radius scaling. -/ def clearedMonomial (m : ℕ) (d : Fin 2 →₀ ℕ) : ℂ[X] :=
  X^(m-(d 0+d 1)) * xNumerator^(d 0) * vNumerator^(d 1)
/-- Cleared restriction of a physical polynomial at radius r. -/ def clearedRestriction (b m : ℕ) (r : ℂ) (L : PlanePolynomial) : ℂ[X] :=
  ∑ d ∈ (flatten b L).support,
    C ((flatten b L).coeff d * r^(d 0+d 1)) * clearedMonomial m d
/-- Lift both coefficient polynomials and then substitute the energy parameter. -/
def liftedAffine (b m : ℕ) (η : ℂ) (p₀ p₁ : ℂ[X]) : PlanePolynomial :=
  affineEnergySubstitution b η (shiftedLift b m p₀) (shiftedLift b m p₁)
/-- The corresponding cleared polynomial at radius and parameter q. -/ def clearedAffine (b m : ℕ) (p₀ p₁ : ℂ[X]) (q : ℂ × ℂ) : ℂ[X] :=
  clearedRestriction b m q.1 (shiftedLift b m p₀) +
    C q.2 * clearedRestriction b m q.1 (shiftedLift b m p₁)

/-- Unique closed-disk denominator zero, interior, simple, off the center and uncancelled. -/
structure DiskMark (A B : ℂ[X]) (z : ℂ) : Prop where
  inside : ‖z‖ < 1
  notCenter : z ≠ 0
  zero : B.eval z = 0
  simple : B.derivative.eval z ≠ 0
  numerator_ne_zero : A.eval z ≠ 0
  unique : ∀ w : ℂ, ‖w‖ ≤ 1 → B.eval w = 0 → w = z
/-- Choose the unique marked root when available, otherwise zero. -/ def diskRoot (A B : ℂ[X]) : ℂ := by
  classical
  exact if h : ∃ z, DiskMark A B z then h.choose else 0

/-- An affine input with the same degree cap on its constant and linear parts. -/
structure AffineTrace (m : ℕ) where
  constant : ℂ[X]
  slope : ℂ[X]
  constant_degree : constant.natDegree ≤ 2*m
  slope_degree : slope.natDegree ≤ 2*m
/-- Evaluate the affine input at t. -/ def AffineTrace.input {m : ℕ} (A : AffineTrace m) (t : ℂ) : ℂ[X] := A.constant+C t*A.slope
/-- Its physical polynomial after lifting and substitution. -/
def AffineTrace.lifted {m : ℕ} (A : AffineTrace m) (b : ℕ) (η : ℂ) : PlanePolynomial :=
  liftedAffine b m η A.constant A.slope
/-- Its cleared restriction. -/ def AffineTrace.cleared {m : ℕ} (A : AffineTrace m) (b : ℕ) (q : ℂ × ℂ) : ℂ[X] :=
  clearedAffine b m A.constant A.slope q
/-- Energy at scale η and label t. -/ def movingEnergy (p : ℝ × ℝ) : ℝ := 1+p.1*p.2
/-- Positive radius at that energy. -/ def movingRadius (p : ℝ × ℝ) : ℝ := Real.sqrt (movingEnergy p)
/-- Radius and label embedded in the complex plane. -/ def movingParameter (p : ℝ × ℝ) : ℂ × ℂ := (↑(movingRadius p), ↑p.2)

/-- An affine numerator and denominator at shear exponent b. -/
structure OvalLift (b m : ℕ) where
  A : AffineTrace m
  B : AffineTrace m
namespace OvalLift
variable {b m : ℕ} (L : OvalLift b m)
/-- Physical numerator polynomial. -/ def T (η : ℝ) : PlanePolynomial := L.A.lifted b (η : ℂ)
/-- Physical denominator polynomial. -/ def S (η : ℝ) : PlanePolynomial := L.B.lifted b (η : ℂ)
/-- Cleared numerator at (η,t). -/ def numerator (p : ℝ × ℝ) : ℂ[X] := L.A.cleared b (movingParameter p)
/-- Cleared denominator at (η,t). -/ def denominator (p : ℝ × ℝ) : ℂ[X] := L.B.cleared b (movingParameter p)
/-- The marked root in normalized coordinates. -/ def root (p : ℝ × ℝ) : ℂ := diskRoot (L.numerator p) (L.denominator p)
/-- Its physical point. -/ def mark (p : ℝ × ℝ) : Plane := fiberPoint b (↑(movingRadius p)) (L.root p)
/-- Simple-pole quotient including the factor from dZ. -/ def residue (p : ℝ × ℝ) : ℂ :=
  ↑(movingRadius p) * (L.numerator p).eval (L.root p) /
    (L.denominator p).derivative.eval (L.root p)
/-- Actual physical one-form in the normalized fiber coordinate. -/ def pullback (p : ℝ × ℝ) : ℂ → ℂ :=
  fiberPullback (evalPlane (differentialCoefficient b (L.T p.1) 0))
    (evalPlane (differentialCoefficient b (L.T p.1) 1)) (evalPlane (L.S p.1))
    (fiberPoint b (↑(movingRadius p)))

/-- Positive energy and a genuine disk mark. -/
structure Valid (p : ℝ × ℝ) : Prop where
  positive : 0 < movingEnergy p
  disk : DiskMark (L.numerator p) (L.denominator p) (L.root p)
/-- Residue of the physical pullback as a function of the energy h. -/ def physicalResidue (η h : ℝ) : ℂ :=
  TauCeti.Contour.residue (L.pullback (η,(h-1)/η)) (L.root (η,(h-1)/η))
/-- The marked point as a function of h. -/ def physicalMark (η h : ℝ) : Plane := L.mark (η,(h-1)/η)

/-- Physical transversality, pole of order one, removable center, holomorphy elsewhere and no real oval singularity. -/
structure PhysicalOvalMark (p : ℝ × ℝ) : Prop where
  valid : L.Valid p
  energy : evalPlane (shearedEnergy b) (L.mark p) = (movingEnergy p : ℂ)
  zero : evalPlane (L.S p.1) (L.mark p) = 0
  transverse : evalPlane (polynomialDenominator (L.S p.1) (shearedEnergy b)) (L.mark p) ≠ 0
  residue : TauCeti.Contour.residue (L.pullback p) (L.root p) = L.residue p
  genuine : L.residue p ≠ 0
  regularCoordinate : deriv (fiberPoint b (↑(movingRadius p))) (L.root p) ≠ 0
  numerator_ne_zero : evalPlane (L.T p.1) (L.mark p) ≠ 0
  order : meromorphicOrderAt (L.pullback p) (L.root p) = -1
  center : ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ z ≠ 0, L.pullback p z = f z
  analyticElsewhere : ∀ z ≠ 0, ‖z‖ ≤ 1 → z ≠ L.root p → AnalyticAt ℂ (L.pullback p) z
  real_no_zero : ∀ x y : ℝ, x^2+(y-x^b)^2=movingEnergy p →
    evalPlane (L.S p.1) ((x : ℂ),(y : ℂ)) ≠ 0
  unique : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 →
    evalPlane (L.S p.1) (fiberPoint b ↑(movingRadius p) z) = 0 → z = L.root p
  analyticMark : AnalyticAt ℝ (L.physicalMark p.1) (movingEnergy p)
  analyticResidue : AnalyticAt ℝ (L.physicalResidue p.1) (movingEnergy p)
/-- The same pullback extended through the puncture by clearing common powers. -/ def clearedDifferential (p : ℝ × ℝ) (z : ℂ) : ℂ :=
  (movingRadius p : ℂ)*(L.numerator p).eval z/(L.denominator p).eval z
/-- Off zero the cleared differential agrees with the physical pullback. -/
theorem pullback_eq (hb : 2 ≤ b) {p : ℝ × ℝ} (he : p.1 ≠ 0)
    (hp : 0 < movingEnergy p) {z : ℂ} (hz : z ≠ 0) :
    L.pullback p z = ↑(movingRadius p)*(L.numerator p).eval z/(L.denominator p).eval z := by sorry
end OvalLift

/-! ## Proposition 3.2 for arbitrary parameter degree -/

/-- Bivariate polynomial with separate caps on t and Z degrees. -/
structure PolynomialTrace (m e : ℕ) where
  polynomial : Polynomial ℂ[X]
  parameter_degree : polynomial.natDegree ≤ e
  coefficient_degree : ∀ j, (polynomial.coeff j).natDegree ≤ 2*m
namespace PolynomialTrace
variable {m e : ℕ} (A : PolynomialTrace m e)
/-- Evaluate the outer variable at t. -/ def input (t : ℂ) : ℂ[X] := A.polynomial.eval (C t)
/-- Specialization preserves the Z degree cap used in the constant slice. -/
theorem input_degree (t : ℂ) : (A.input t).natDegree ≤ 2*m := by sorry
/-- Lift each coefficient of t before substituting (H−1)/η. -/ def lifted (b : ℕ) (η : ℂ) : PlanePolynomial :=
  ∑ j ∈ Finset.range (e+1), (MvPolynomial.C η⁻¹ * (shearedEnergy b - 1))^j *
    shiftedLift b m (A.polynomial.coeff j)
/-- Regard a fixed parameter slice as a constant affine input. -/ def atParameter (t : ℂ) : AffineTrace m :=
  ⟨A.input t, 0, A.input_degree t, by simp⟩
/-- Cleared restriction at a fixed parameter. -/ def cleared (b : ℕ) (q : ℂ × ℂ) : ℂ[X] := (A.atParameter q.2).cleared b q
end PolynomialTrace

/-- Two polynomial inputs of the prescribed bidegree. -/
structure PolynomialOvalLift (b m e : ℕ) where
  A : PolynomialTrace m e
  B : PolynomialTrace m e
namespace PolynomialOvalLift
variable {b m e : ℕ} (L : PolynomialOvalLift b m e)
/-- Constant affine slice of the two inputs. -/ def atParameter (t : ℝ) : OvalLift b m :=
  ⟨L.A.atParameter (t : ℂ), L.B.atParameter (t : ℂ)⟩
/-- Physical numerator polynomial. -/ def T (η : ℝ) : PlanePolynomial := L.A.lifted b (η : ℂ)
/-- Physical denominator polynomial. -/ def S (η : ℝ) : PlanePolynomial := L.B.lifted b (η : ℂ)
/-- Cleared numerator at (η,t). -/ def numerator (p : ℝ × ℝ) : ℂ[X] := L.A.cleared b (movingParameter p)
/-- Cleared denominator at (η,t). -/ def denominator (p : ℝ × ℝ) : ℂ[X] := L.B.cleared b (movingParameter p)
/-- The marked root in normalized coordinates. -/ def root (p : ℝ × ℝ) : ℂ := diskRoot (L.numerator p) (L.denominator p)
/-- Its physical point. -/ def mark (p : ℝ × ℝ) : Plane := fiberPoint b (↑(movingRadius p)) (L.root p)
/-- Simple-pole quotient including the factor from dZ. -/ def residue (p : ℝ × ℝ) : ℂ :=
  ↑(movingRadius p) * (L.numerator p).eval (L.root p) /
    (L.denominator p).derivative.eval (L.root p)
/-- Actual physical one-form in the normalized fiber coordinate. -/ def pullback (p : ℝ × ℝ) : ℂ → ℂ :=
  fiberPullback (evalPlane (differentialCoefficient b (L.T p.1) 0))
    (evalPlane (differentialCoefficient b (L.T p.1) 1)) (evalPlane (L.S p.1))
    (fiberPoint b (↑(movingRadius p)))
/-- Residue of the moving physical pullback as a function of t. -/ def physicalResidue (η t : ℝ) : ℂ :=
  TauCeti.Contour.residue (L.pullback (η,t)) (L.root (η,t))
/-- Residue of the original rational differential in Z at the selected root. -/ def referenceResidue (t : ℝ) : ℂ :=
  let A := L.A.input (t : ℂ)
  let B := L.B.input (t : ℂ)
  TauCeti.Contour.residue (fun w => A.eval w / B.eval w) (diskRoot A B)
/-- Valid disk data at this parameter. -/ abbrev Valid (p : ℝ × ℝ) : Prop := (L.atParameter p.2).Valid p

/-- Unique enclosed physical pole with nonsingular coordinate, removable center and no additional disk singularity. -/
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

/-- Degree caps, analytic physical marks and uniform convergence of residues and first derivatives on J. -/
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
end PolynomialOvalLift

/-- The full transfer on any compact parameter set with the specified unique simple poles. -/
theorem polynomial_moving_oval_transfer {b m e : ℕ} (hb : 2 ≤ b)
    (A B : Polynomial (ℂ[X]))
    (hAe : A.natDegree ≤ e) (hBe : B.natDegree ≤ e)
    (hAm : ∀ j, (A.coeff j).natDegree ≤ 2*m)
    (hBm : ∀ j, (B.coeff j).natDegree ≤ 2*m)
    {J : Set ℝ} (hJ : IsCompact J)
    (h : ∀ t ∈ J, ∃ z, DiskMark (A.eval (C (t : ℂ))) (B.eval (C (t : ℂ))) z) :
    let L : PolynomialOvalLift b m e := ⟨⟨A,hAe,hAm⟩,⟨B,hBe,hBm⟩⟩
    L.TransferOn J := by sorry

/-! ## The fixed pencil and crossings of Lemma 4.1 -/
/-- Pair radius with indices starting at zero. -/ def radius (n j : ℕ) : ℚ := 16 ^ (j + 1) / 16 ^ n
/-- Alternating signed asymmetry. -/ def asymmetry (j : ℕ) : ℚ := (-1) ^ (j + 1) / 32
/-- Factor for one pair of poles. -/ noncomputable def pairFactor (n j : ℕ) : ℚ[X] := X ^ 2 - C ((radius n j) ^ 2)
/-- Product over all pole pairs. -/ noncomputable def denominator (n : ℕ) : ℚ[X] := ∏ j ∈ Finset.range n, pairFactor n j
/-- Numerator after clearing the rational function. -/ noncomputable def numerator (n : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range n,
    C (2 * radius n j) * (C (radius n j) + C (asymmetry j) * X) *
      ∏ k ∈ (Finset.range n).erase j, pairFactor n k
/-- Rational affine pencil with parameter t. -/ noncomputable def pencil {K : Type*} [Field K] [CharZero K] (n : ℕ) (t : K) : K[X] :=
  -(denominator n).map (Rat.castHom K) - C t * (numerator n).map (Rat.castHom K)
/-- Rational function g whose real level determines t. -/ noncomputable def inverseFunction (n : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n,
    ((1 + (asymmetry j : ℂ)) * (radius n j : ℂ) / (w - (radius n j : ℂ)) -
      (1 - (asymmetry j : ℂ)) * (radius n j : ℂ) / (w + (radius n j : ℂ)))
/-- Map the unit disk to the disk of radius R about 2i. -/
noncomputable def circleCoordinate (R : ℚ) : ℂ[X] := C (2 * Complex.I) + C (R : ℂ) * X
/-- Pencil in the circle coordinate. -/ noncomputable def circleDenominator (n : ℕ) (R : ℚ) (t : ℂ) : ℂ[X] :=
  (pencil n t).comp (circleCoordinate R)
/-- Weighted derivative giving the power residue, including the coordinate scale. -/
noncomputable def circleNumerator (n N : ℕ) (R : ℚ) (t : ℂ) : ℂ[X] :=
  C (R : ℂ) * circleCoordinate R ^ N * (pencil n t).derivative.comp (circleCoordinate R)
/-- The pencil has degree exactly 2n for every parameter. -/
theorem pencil_natDegree {K : Type*} [Field K] [CharZero K] (n : ℕ) (t : K) :
    (pencil n t).natDegree = 2 * n := by sorry
/-- Positive pole height viewed as a real number. -/ noncomputable def poleHeight (n j : ℕ) : ℝ := radius n j
/-- Weight v/(1+v²) at a rescaled height. -/ noncomputable def stripWeight (v : ℝ) : ℝ := v / (1 + v ^ 2)
section
open Finset
/-- Common factor in the strip equation. -/ def stripBase (v : ℝ) : ℝ := 1 + v ^ 2
/-- Quadratic coefficient of the relative error. -/ def stripQuadratic (v : ℝ) : ℝ := 2 * (1 - v ^ 2) / stripBase v ^ 2
/-- Fourth-order coefficient of the relative error. -/ def stripQuartic (v : ℝ) : ℝ := (stripBase v ^ 2)⁻¹
/-- Relative denominator correction at offset u. -/ def stripError (v u : ℝ) : ℝ := stripQuadratic v * u ^ 2 + stripQuartic v * u ^ 4
/-- Odd part of the offset dependence. -/ def stripOddFactor (v u : ℝ) : ℝ := u / (1 + stripError v u)
/-- Even part of the offset dependence. -/ def stripEvenFactor (v u : ℝ) : ℝ := (1 + u ^ 2 / stripBase v) / (1 + stripError v u)
/-- One pair contribution to the strip equation. -/ def stripSummand (α v u : ℝ) : ℝ :=
  2 * stripWeight v ^ 2 * stripOddFactor v u + α * stripWeight v * stripEvenFactor v u
/-- Sum whose vanishing selects the real level of g. -/ def stripEquation (n : ℕ) (u y : ℝ) : ℝ :=
  ∑ j ∈ range n, stripSummand (asymmetry j : ℝ) (poleHeight n j / y) u
/-- Complex point at height y with horizontal offset u times y. -/ def stripPoint (u y : ℝ) : ℂ := (y : ℂ) * ((u : ℂ) + Complex.I)
end
/-- Closed interval from the first pole height to one. -/ def heightBand (n : ℕ) : Set ℝ := Icc (poleHeight n 0) 1

/-- Continuous offset solving the strip equation inside the thin strip. -/
structure HeightBranch (n : ℕ) where
  offset : ℝ → ℝ
  continuous_offset : ContinuousOn offset (heightBand n)
  strip_root : ∀ y ∈ heightBand n, offset y ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8) ∧
    stripEquation n (offset y) y = 0
/-- The corresponding complex point at height y. -/
def HeightBranch.point {n : ℕ} (B : HeightBranch n) (y : ℝ) : ℂ := stripPoint (B.offset y) y
/-- Read the affine parameter from the real level. -/ def HeightBranch.parameter {n : ℕ} (B : HeightBranch n) (y : ℝ) : ℝ :=
  -((inverseFunction n (B.point y)).re)⁻¹
/-- Image of the height interval in the parameter line. -/
def HeightBranch.parameters {n : ℕ} (B : HeightBranch n) : Set ℝ := B.parameter '' heightBand n
/-- Select the upper half-plane root when there is one. -/ def markedPencilRoot (n : ℕ) (t : ℝ) : ℂ :=
  Classical.epsilon (fun a => 0 < a.im ∧ (pencil n (t : ℂ)).eval a = 0)
/-- Nonzero Gaussian rational with real part one. -/ def rationalPhase (q : ℚ) : ℂ := 1 + (q : ℂ) * Complex.I
/-- Natural subtraction implements the positive part of the shifted floor. -/ def phasesPerGap (N : ℕ) : ℕ := ⌊(N : ℝ) / (64 * Real.pi)⌋₊ - 1
/-- One label per pair of a gap and a phase level. -/ abbrev CrossingIndex (n N : ℕ) := Fin (n - 1) × Fin (phasesPerGap N)
/-- Exact lower count L(D) in §5. -/ def quarticCount (D : ℕ) : ℕ := ((D / 14)^2 / 2 - 1) * phasesPerGap ((D / 14)^2)
/-- A single branch exists before the exponent is chosen. -/
theorem exists_heightBranch {n : ℕ} (hn : 2 ≤ n) : Nonempty (HeightBranch n) := by sorry

/-- Its point is a simple root and the only root above the real axis. -/
theorem HeightBranch.pencil_root {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) {y : ℝ}
    (hy : y ∈ heightBand n) :
    (inverseFunction n (B.point y)).re ≠ 0 ∧
      (pencil n (B.parameter y : ℂ)).eval (B.point y) = 0 ∧
      (pencil n (B.parameter y : ℂ)).derivative.eval (B.point y) ≠ 0 ∧
      ∀ w : ℂ, 0 < w.im → (pencil n (B.parameter y : ℂ)).eval w = 0 → w = B.point y := by sorry

/-- One rational radius less than two works along the entire branch. -/
theorem HeightBranch.exists_enclosing_radius {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) :
    ∃ R : ℚ, 0 < (R : ℝ) ∧ (R : ℝ) < 2 ∧
      ∀ y ∈ heightBand n, ‖B.point y - 2 * Complex.I‖ < (R : ℝ) := by sorry
/-- The parameter set is compact. -/
theorem HeightBranch.parameters_compact {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) :
    IsCompact B.parameters := by sorry
/-- It is a connected interval. -/
theorem HeightBranch.parameters_connected {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) :
    IsConnected B.parameters := by sorry
/-- Root selection agrees with the point read at each height. -/
theorem HeightBranch.markedPencilRoot_parameter {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n)
    {y : ℝ} (hy : y ∈ heightBand n) : markedPencilRoot n (B.parameter y) = B.point y := by sorry
attribute [local instance high] NormedField.toNormedSpace NormedSpace.complexToReal in
/-- The branch is analytic in the pencil parameter. -/
theorem HeightBranch.markedRoot_analytic {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n) :
    AnalyticOnNhd ℝ (markedPencilRoot n) B.parameters := by sorry

/-- For each exponent one phase yields all distinct simple interior zeros with the indicated gap indices. -/
theorem HeightBranch.exists_simple_crossings {n : ℕ} (hn : 2 ≤ n) (B : HeightBranch n)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ (q : ℚ) (y : CrossingIndex n N → ℝ), Function.Injective (B.parameter ∘ y) ∧
      ∀ i, y i ∈ Ioo (poleHeight n i.1) (poleHeight n (i.1 + 1)) ∧
        B.parameter (y i) ∈ interior B.parameters ∧
        (rationalPhase q * (markedPencilRoot n (B.parameter (y i)))^N).re = 0 ∧
        deriv (fun x => (rationalPhase q * (markedPencilRoot n x)^N).re) (B.parameter (y i)) ≠ 0 := by sorry
/-- Normalize the upper root in the circle coordinate. -/ def circleMarkedRoot (n : ℕ) (R : ℚ) (t : ℝ) : ℂ :=
  (markedPencilRoot n t - 2 * Complex.I) / (R : ℂ)
/-- Residue of the stationary quotient A/B at that root. -/ def circleMarkedResidue (n N : ℕ) (R : ℚ) (t : ℝ) : ℂ :=
  TauCeti.Contour.residue
    (fun z => (circleNumerator n N R (t : ℂ)).eval z / (circleDenominator n R (t : ℂ)).eval z)
    (circleMarkedRoot n R t)

/-- A unique genuine pole in the closed unit disk with power residue. -/
structure CircleMarkProperties (n N : ℕ) (R : ℚ) (t : ℝ) : Prop where
  inside : ‖circleMarkedRoot n R t‖ < 1
  notCenter : circleMarkedRoot n R t ≠ 0
  zero : (circleDenominator n R (t : ℂ)).eval (circleMarkedRoot n R t) = 0
  simple : (circleDenominator n R (t : ℂ)).derivative.eval (circleMarkedRoot n R t) ≠ 0
  numerator_ne_zero : (circleNumerator n N R (t : ℂ)).eval (circleMarkedRoot n R t) ≠ 0
  unique : ∀ w : ℂ, ‖w‖ ≤ 1 → (circleDenominator n R (t : ℂ)).eval w = 0 → w = circleMarkedRoot n R t
  denominator_at_center : (circleDenominator n R (t : ℂ)).eval 0 ≠ 0
  residue : circleMarkedResidue n N R t = (markedPencilRoot n t)^N

/-- A single circle, phase and branch with all the indexed simple zeros. -/
structure FrozenCircleWitness (n N : ℕ) where
  branch : HeightBranch n
  radius : ℚ
  phase : ℚ
  radius_pos : 0 < (radius : ℝ)
  radius_lt_two : (radius : ℝ) < 2
  marks : ∀ t ∈ branch.parameters, CircleMarkProperties n N radius t
  parameters : CrossingIndex n N → ℝ
  distinct : Function.Injective parameters
  simpleZeros : ∀ i, parameters i ∈ interior branch.parameters ∧
    (rationalPhase phase * circleMarkedResidue n N radius (parameters i)).re = 0 ∧
    deriv (fun t => (rationalPhase phase * circleMarkedResidue n N radius t).re) (parameters i) ≠ 0
/-- The simultaneous circle and simple-zero certificate for the displayed pencil. -/
theorem exists_frozen_circle_witness {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) :
    Nonempty (FrozenCircleWitness n N) := by sorry
end Lower
end SingleResidueQuartic

/-! ## Section 5. A single family and one nest of actual limit cycles -/
namespace PlanarDynamics
open Bornology
/-- Haibo Lu, NestTransport, Apache-2.0. Disjoint images with strictly nested unique bounded complementary components containing the same center. -/
def OneNest {I X : Type*} [MetricSpace X] (c : X) (K : I → Set X) : Prop :=
  (∀ i j, i ≠ j → Disjoint (K i) (K j)) ∧
  (∀ i, c ∈ connectedComponentIn (K i)ᶜ c ∧ IsBounded (connectedComponentIn (K i)ᶜ c) ∧
    ∀ p ∉ K i, IsBounded (connectedComponentIn (K i)ᶜ p) ↔ p ∈ connectedComponentIn (K i)ᶜ c) ∧
  (∀ i j, i ≠ j → connectedComponentIn (K i)ᶜ c ⊂ connectedComponentIn (K j)ᶜ c ∨
    connectedComponentIn (K j)ᶜ c ⊂ connectedComponentIn (K i)ᶜ c)
end PlanarDynamics
namespace SingleResidueQuartic.Lower
open Function PlanarDynamics
open scoped Interval
/-- Embed a real point in the complex plane of two coordinates. -/ def realPoint (q : ℝ × ℝ) : Plane := (↑q.1, ↑q.2)
/-- Take real parts coefficientwise. -/ def realPartPolynomial (F : PlanePolynomial) : RealPlanePolynomial :=
  AddMonoidAlgebra.map Complex.reCLM.toAddMonoidHom F
/-- First component −G of the vector field dual to E dX + G dY. -/
def physicalFieldX (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (ε : ℝ) : RealPlanePolynomial :=
  -realPartPolynomial (paddedCoefficients b D μ (ε : ℂ) T S).2
/-- Second component E of that vector field. -/ def physicalFieldY (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (ε : ℝ) : RealPlanePolynomial :=
  realPartPolynomial (paddedCoefficients b D μ (ε : ℂ) T S).1
/-- The complete polynomial vector field. -/ def physicalField (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) : ℝ → (ℝ × ℝ) → ℝ × ℝ :=
  polynomialField (physicalFieldX b D μ T S) (physicalFieldY b D μ T S)
/-- Sheared vertical coordinate on real inputs. -/ def flatVReal (b : ℕ) (q : ℝ × ℝ) : ℝ := q.2 - q.1^b
/-- Squared radius in the sheared coordinates. -/ def realEnergy (b : ℕ) (q : ℝ × ℝ) : ℝ := q.1^2+(flatVReal b q)^2
/-- Complex circle coordinate of a real phase point. -/ def realCoordinate (b : ℕ) (q : ℝ × ℝ) : ℂ := ⟨q.1, flatVReal b q⟩
/-- Global coordinate homeomorphism for the real plane. -/ def shearChart (b : ℕ) : (ℝ × ℝ) ≃ₜ ℂ where
  toFun := realCoordinate b
  invFun z := (z.re, z.re^b+z.im)
  left_inv q := by simp [realCoordinate,flatVReal]
  right_inv z := by apply Complex.ext <;> simp [realCoordinate,flatVReal]
  continuous_toFun := by
    change Continuous (fun q : ℝ × ℝ => Complex.equivRealProdCLM.symm (q.1,flatVReal b q))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk (by unfold flatVReal; fun_prop))
  continuous_invFun := by fun_prop
/-- Evaluate at a real point. -/ def evalPhysical (F : PlanePolynomial) (q : ℝ × ℝ) : ℂ := evalPlane F (realPoint q)
/-- Modulus squared of the denominator on the real plane. -/
def speedFactor (S : PlanePolynomial) (q : ℝ × ℝ) : ℝ := Complex.normSq (evalPhysical S q)
/-- The product μ T times the conjugate of S on real points. -/ def weightedProduct (μ : ℂ) (T S : PlanePolynomial) (q : ℝ × ℝ) : ℂ :=
  μ * evalPhysical T q * star (evalPhysical S q)
/-- Half the angular speed with both perturbation terms. -/ def angularK (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (e : ℝ) (q : ℝ × ℝ) : ℝ :=
  speedFactor S q-e*(weightedProduct μ T S q*realCoordinate b q).im/(2*realEnergy b q)
    +e^2*q.1^(D+1)/(2*realEnergy b q)
/-- Physical section over the positive horizontal ray in the chart. -/ def realLaunch (b : ℕ) (h : ℝ) : ℝ × ℝ := (Real.sqrt h,(Real.sqrt h)^b)
/-- Parametrized real reference oval. -/ def anglePoint (b : ℕ) (h θ : ℝ) : ℝ × ℝ :=
  (Real.sqrt h*Real.cos θ,(Real.sqrt h*Real.cos θ)^b+Real.sqrt h*Real.sin θ)

/-- The energy band is open, positive and free of real zeros of S. -/
structure RegularAnnulus (b : ℕ) (S : PlanePolynomial) (J : Set ℝ) : Prop where
  open_set : IsOpen J
  positive : J ⊆ Ioi 0
  denominator : ∀ q, realEnergy b q ∈ J → evalPhysical S q ≠ 0
section
open MvPolynomial

/-- The reference field is nonzero and the energy gradient is regular throughout the band. -/
theorem regularAnnulus_nonsingular {b D : ℕ} {μ : ℂ} {T S : PlanePolynomial} {J : Set ℝ}
    (A : RegularAnnulus b S J) {q : ℝ × ℝ} (hq : realEnergy b q∈J) :
    physicalField b D μ T S 0 q≠0 ∧
      (evalPhysical (pderiv 0 (shearedEnergy b)) q≠0 ∨ evalPhysical (pderiv 1 (shearedEnergy b)) q≠0) := by sorry
/-- Each positive level is the entire indicated sheared oval. -/
theorem anglePoint_range (b : ℕ) {h : ℝ} (hh : 0 < h) :
    range (anglePoint b h) = {q | realEnergy b q=h} := by sorry
end
/-- First-return energy to this section for the physical field. -/
def shearedReturn (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (J : Set ℝ) : ℝ × ℝ → ℝ :=
  actualEnergyReturn (physicalField b D μ T S) (realLaunch b) (realLaunch b '' J) (realEnergy b)
/-- Full angular integral around the reference oval. -/ def angularVariation (b : ℕ) (μ : ℂ) (T S : PlanePolynomial) (h : ℝ) : ℝ :=
  ∫ θ in 0..2*Real.pi, (μ*evalPhysical T (anglePoint b h θ)*realCoordinate b (anglePoint b h θ) /
    evalPhysical S (anglePoint b h θ)).re

/-- A genuine turn in the prescribed band at positive angular speed. -/
structure ShearedTurnAt (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (J : Set ℝ)
    (φ : (ℝ × ℝ) × ℝ → ℝ × ℝ) (q : ℝ × ℝ) (τ : ℝ) : Prop where
  first : ActualTurnAt (physicalField b D μ T S) (realLaunch b) (realLaunch b '' J) φ q τ
  band : ∀ t ∈ Icc 0 τ, realEnergy b (φ (q,t)) ∈ J
  angular_pos : ∀ t ∈ Icc 0 τ, 0 < angularK b D μ T S q.1 (φ (q,t))
namespace OvalLift
variable {b m : ℕ} (L : OvalLift b m)

/-- The angular integral equals the imaginary part of the full contour integral. -/
theorem angularVariation_eq_contour (hb : 2 ≤ b) (μ : ℂ) {p : ℝ × ℝ}
    (he : p.1 ≠ 0) (h : L.Valid p) :
    angularVariation b μ (L.T p.1) (L.S p.1) (movingEnergy p) =
      (circleIntegral (fun z => μ*L.clearedDifferential p z) 0 1).im := by sorry

/-- The contour is evaluated by the single residue. -/
theorem circleIntegral_clearedDifferential (μ : ℂ) {p : ℝ × ℝ} (h : L.Valid p) :
    circleIntegral (fun z => μ*L.clearedDifferential p z) 0 1 =
      2*(Real.pi : ℂ)*Complex.I*(μ*L.residue p) := by sorry

/-- On the whole valid interval the actual first variation is 2π times the real part of the weighted physical residue. -/
theorem actual_firstVariation_eq_residue (hb : 2 ≤ b) (D : ℕ) (μ : ℂ)
    {η : ℝ} (he : η ≠ 0) {J : Set ℝ} (hJ : IsOpen J)
    (h : ∀ u ∈ J, L.Valid (η,(u-1)/η))
    (hdegree : ∀ e, (physicalFieldX b D μ (L.T η) (L.S η) e).totalDegree ≤ D ∧
      (physicalFieldY b D μ (L.T η) (L.S η) e).totalDegree ≤ D) {u : ℝ} (hu : u ∈ J) :
    firstVariation (shearedReturn b D μ (L.T η) (L.S η) J) u =
      2*Real.pi*(μ*L.physicalResidue η u).re := by sorry
end OvalLift

/-- Actual fixed label with a positive nonunit derivative of the analytic first return and a witnessed turn. -/
structure ShearedHyperbolicCycle (b D : ℕ) (μ : ℂ) (T S : PlanePolynomial) (J : Set ℝ)
    (ε h : ℝ) where
  flow : (ℝ × ℝ) × ℝ → ℝ × ℝ
  time : ℝ
  turn : ShearedTurnAt b D μ T S J flow (ε,h) time
  label : h ∈ J
  fixed : shearedReturn b D μ T S J (ε,h)=h
  return_analytic : AnalyticAt ℝ (fun u => shearedReturn b D μ T S J (ε,u)) h
  nearby_actual : ∀ᶠ u in 𝓝 h, IsEnergyFirstReturn (physicalField b D μ T S)
    (realLaunch b) (realLaunch b '' J) (realEnergy b) (ε,u) (shearedReturn b D μ T S J (ε,u))
  positive_multiplier : 0 < deriv (fun u => shearedReturn b D μ T S J (ε,u)) h
  nonunit_multiplier : deriv (fun u => shearedReturn b D μ T S J (ε,u)) h ≠ 1
namespace ShearedHyperbolicCycle
variable {b D : ℕ} {μ : ℂ} {T S : PlanePolynomial} {J : Set ℝ} {ε h : ℝ}
    (C : ShearedHyperbolicCycle b D μ T S J ε h)
/-- Physical trajectory of this turn. -/ def path : ℝ → ℝ × ℝ := fun t => C.flow ((ε,h),t)
/-- Its image on the closed one-turn time interval. -/ def image : Set (ℝ × ℝ) := C.path '' Icc 0 C.time
/-- Nonconstant global periodic solution with least positive period, isolation among periodic images and transverse launch. -/
def IsActualLimitCycle {e h : ℝ} (C : ShearedHyperbolicCycle b D μ T S J e h) : Prop :=
    (∃ γ : ℝ → ℝ × ℝ, IsIntegralCurve γ (fun _ => physicalField b D μ T S e) ∧
      EqOn γ C.path (Icc 0 C.time) ∧ range γ=C.image ∧
      (∃ t s, γ t≠γ s) ∧ IsLeast {p : ℝ | 0<p ∧ Periodic γ p} C.time) ∧
    (∃ U : Set (ℝ × ℝ), IsOpen U ∧ C.image⊆U ∧
      ∀ (ψ : ℝ → ℝ × ℝ) (τ : ℝ), 0<τ → Periodic ψ τ →
        IsIntegralCurve ψ (fun _ => physicalField b D μ T S e) →
        range ψ⊆U → range ψ=C.image) ∧
    0<deriv (fun t => flatVReal b (C.path t)) 0
end ShearedHyperbolicCycle
/-- The gap and phase labels for this degree. -/ abbrev QuarticIndex (D : ℕ) := CrossingIndex ((D/14)^2/2) ((D/14)^2)

/-- One rational scale, one genuine family of exact degree off zero and a common threshold for continued simple zeros and hyperbolic cycles. -/
structure FrozenQuarticCycles (D : ℕ) where
  circle : FrozenCircleWitness ((D/14)^2/2) ((D/14)^2)
  lift : OvalLift (D/14) ((D/14)^2)
  η : ℚ
  η_pos : 0<(η:ℝ)
  inputs : ∀ t : ℂ, lift.A.input t=circleNumerator ((D/14)^2/2) ((D/14)^2) circle.radius t ∧
    lift.B.input t=circleDenominator ((D/14)^2/2) circle.radius t
  family : ResidueReturnFamily D
  genuine : family.Genuine
  fieldX_eq : family.fieldX=physicalFieldX (D/14) D (rationalPhase circle.phase) (lift.T η) (lift.S η)
  fieldY_eq : family.fieldY=physicalFieldY (D/14) D (rationalPhase circle.phase) (lift.T η) (lift.S η)
  field_rational : RationalQuadraticFamily family.fieldX ∧ RationalQuadraticFamily family.fieldY
  degree_exact : ∀ ε : ℝ, ε≠0 → (family.fieldY ε).totalDegree=D
  energy_eq : family.H=shearedEnergy (D/14)
  differential_eq : family.P=differentialCoefficient (D/14) (lift.T η) 0 ∧
    family.Q=differentialCoefficient (D/14) (lift.T η) 1 ∧ family.S=lift.S η
  mark_eq : family.z=lift.physicalMark η
  phase_eq : family.μ=rationalPhase circle.phase ∧ family.c=0 ∧ family.u=fun _ => 2*Real.pi
  section_eq : family.launch=realLaunch (D/14) ∧ family.sectionLabels=family.J
  interval_eq : family.interval=(fun t : ℝ => 1+(η:ℝ)*t) '' circle.branch.parameters
  open_interval : ∃ a c : ℝ, circle.branch.parameters⊆Ioo a c ∧ family.J=Ioo (1+(η:ℝ)*a) (1+(η:ℝ)*c)
  valid_mark : ∀ h∈family.J, lift.PhysicalOvalMark ((η:ℝ),(h-1)/(η:ℝ))
  return_eq : family.ret=shearedReturn (D/14) D (rationalPhase circle.phase) (lift.T η) (lift.S η) family.J
  firstIntegral : ∀ q, fderiv ℝ (realEnergy (D/14)) q (family.field 0 q)=0
  annulus_connected : IsOpen {q : ℝ × ℝ | realEnergy (D/14) q∈family.J} ∧
    IsConnected {q : ℝ × ℝ | realEnergy (D/14) q∈family.J}
  initial : QuarticIndex D → ℝ
  initial_injective : Injective initial
  initial_simple : ∀ i, initial i∈interior family.interval ∧ family.variation (initial i)=0 ∧
    deriv family.variation (initial i)≠0
  branches : QuarticIndex D → ℝ → ℝ
  branch_initial : ∀ i, branches i 0=initial i ∧ AnalyticAt ℝ (branches i) 0
  threshold : ℝ
  threshold_pos : 0<threshold
  cycles : ∀ ε∈Ioo 0 threshold, Injective (fun i => branches i ε) ∧
    (∀ i, branches i ε∈interior family.interval) ∧
    ∃ C : ∀ i, ShearedHyperbolicCycle (D/14) D (rationalPhase circle.phase)
        (lift.T η) (lift.S η) family.J ε (branches i ε),
      OneNest ((shearChart (D/14)).symm 0) (fun i => (C i).image)
/-- The size of the label set is exactly L(D). -/
theorem quarticIndex_card (D : ℕ) : Fintype.card (QuarticIndex D)=quarticCount D := by sorry
/-- Simultaneous lower construction whenever its explicit count is positive. -/
theorem exists_frozen_quartic_cycles {D : ℕ} (hD : 28≤D) (hL : 0<quarticCount D) :
    Nonempty (FrozenQuarticCycles D) := by sorry
namespace FrozenQuarticCycles
variable {D : ℕ} (C : FrozenQuarticCycles D)
/-- The witness supplies such a regular annulus. -/
theorem regularAnnulus (C : FrozenQuarticCycles D) :
    RegularAnnulus (D/14) (C.lift.S C.η) C.family.J := by sorry

/-- On the whole open interval of this witness the first variation is the imaginary part of this single-pole contour. -/
theorem physical_contour (hD : 28 ≤ D) {h : ℝ} (hh : h ∈ C.family.J) :
    C.family.variation h = (circleIntegral
      (fun z => C.family.μ * C.lift.clearedDifferential ((C.η : ℝ),(h-1)/(C.η : ℝ)) z) 0 1).im := by sorry

/-- The same branches give isolated periodic images in one nest for every perturbation below the threshold. -/
theorem actual_nested_limit_cycles (C : FrozenQuarticCycles D) {ε : ℝ}
    (he : ε∈Ioo 0 C.threshold) :
    Injective (fun i => C.branches i ε) ∧ (∀ i, C.branches i ε∈interior C.family.interval) ∧
    ∃ B : ∀ i, ShearedHyperbolicCycle (D/14) D (rationalPhase C.circle.phase)
        (C.lift.T C.η) (C.lift.S C.η) C.family.J ε (C.branches i ε),
      OneNest ((shearChart (D/14)).symm 0) (fun i => (B i).image) ∧
      ∀ i, (B i).IsActualLimitCycle := by sorry
/-- All their distinct fixed labels lie in the one counting interval. -/
theorem count_actual_fixed_points {ε : ℝ} (he : ε∈Ioo 0 C.threshold) :
    (quarticCount D : ℕ∞) ≤ {h∈C.family.interval | C.family.ret (ε,h)=h}.encard := by sorry
/-- The count survives the right limsup for this very family. -/
theorem limsup_lower : (quarticCount D : ℕ∞) ≤ fixedPointLimsup C.family.ret C.family.interval := by sorry
end FrozenQuarticCycles
/-- Exact count in the genuine supremum. -/
theorem quarticCount_le_genuine_fixedPointSup {D : ℕ} (hD : 28≤D) (hL : 0<quarticCount D) :
    (quarticCount D : ℕ∞) ≤ fixedPointSup (fun x : {F : ResidueReturnFamily D // F.Genuine} => x.val) := by sorry
/-- The identical bound in the relaxed supremum. -/
theorem quarticCount_le_relaxed_fixedPointSup {D : ℕ} (hD : 28≤D) (hL : 0<quarticCount D) :
    (quarticCount D : ℕ∞) ≤ fixedPointSup (id : ResidueReturnFamily D → ResidueReturnFamily D) := by sorry
/-- A uniform quartic lower estimate for L(D) from degree 448 onward. -/
theorem quarticCount_growth {D : ℕ} (hD : 448≤D) :
    D^4≤(2048*28^4)*quarticCount D := by sorry
/-- In particular, the existence condition holds at every such degree. -/
theorem quarticCount_pos_of_large {D : ℕ} (hD : 448≤D) : 0<quarticCount D := by sorry

/-- Agreement with the floor formula in §5. -/
theorem quarticCount_eq_paper {D : ℕ} (hD : 28 ≤ D) :
    let b : ℝ := (⌊(D : ℝ) / 14⌋ : ℤ)
    (quarticCount D : ℝ) =
      (((⌊b ^ 2 / 2⌋ : ℤ) : ℝ) - 1) *
        max 0 (((⌊b ^ 2 / (64 * Real.pi)⌋ : ℤ) : ℝ) - 1) := by sorry

/-- Leading coefficient of the constructed count over all natural degrees. -/
theorem quarticCount_tendsto :
    Tendsto (fun D : ℕ => (quarticCount D : ℝ) / (D : ℝ) ^ 4)
      atTop (𝓝 (1 / (128 * Real.pi * 14 ^ 4))) := by sorry
end SingleResidueQuartic.Lower

/-! ## Section 6. The separate literal degree-24 example -/
namespace SingleResidueQuartic.Finite24
open Function SingleResidueQuartic.Lower
/-- Radius of the fixed enclosing circle. -/ def R : ℚ := 15/8
/-- Fixed energy scaling. -/ def etaQ : ℚ := 1 / 2^200
/-- The specified nonzero perturbation. -/ def epsilonQ : ℚ := 1 / 2^750
/-- Half-width in the u coordinate. -/ def widthQ : ℚ := 1 / 2^68
/-- Energy corresponding to the bracket coordinate u. -/ def hReal (u : ℝ) : ℝ := 1+(etaQ:ℝ)*(1/2+u)

/-- The degree-24 field at ε = 2⁻⁷⁵⁰ has actual first returns on the entire bracket, opposite endpoint signs, one attracting fixed point and an isolated periodic image. -/
theorem physical_certificate :
    let T := liftedAffine 2 6 (etaQ : ℂ)
      (circleNumerator 2 9 R 0) (circleNumerator 2 9 R 1-circleNumerator 2 9 R 0)
    let S := liftedAffine 2 6 (etaQ : ℂ)
      (circleDenominator 2 R 0) (circleDenominator 2 R 1-circleDenominator 2 R 0)
    let fixedEnergyReturn := fun h : ℝ => shearedReturn 2 24 1 T S (Ioi 0) ((epsilonQ:ℝ),h)
    (physicalFieldX 2 24 1 T S (epsilonQ:ℝ)).totalDegree ≤ 23 ∧
    (physicalFieldY 2 24 1 T S (epsilonQ:ℝ)).totalDegree = 24 ∧
    (∀ v : ℝ, |v| ≤ (widthQ:ℝ) →
      IsEnergyFirstReturn (physicalField 2 24 1 T S) (realLaunch 2) (realLaunch 2 '' Ioi 0)
        (realEnergy 2) ((epsilonQ:ℝ),hReal v) (fixedEnergyReturn (hReal v))) ∧
    hReal (-(widthQ:ℝ)) < fixedEnergyReturn (hReal (-(widthQ:ℝ))) ∧
    fixedEnergyReturn (hReal (widthQ:ℝ)) < hReal (widthQ:ℝ) ∧
    ∃ u : ℝ, |u| < (widthQ:ℝ) ∧ fixedEnergyReturn (hReal u)=hReal u ∧
      0 < deriv fixedEnergyReturn (hReal u) ∧ deriv fixedEnergyReturn (hReal u)<1 ∧
      (∀ v : ℝ, |v| ≤ (widthQ:ℝ) → fixedEnergyReturn (hReal v)=hReal v → v=u) ∧
      (∀ v : ℝ, |v| ≤ (widthQ:ℝ) →
        Tendsto (fun n : ℕ => fixedEnergyReturn^[n] (hReal v)) atTop (𝓝 (hReal u))) ∧
      ∃ τ : ℝ, ∃ γ : ℝ → ℝ × ℝ, 0<τ ∧
        IsIntegralCurve γ (fun _ => physicalField 2 24 1 T S (epsilonQ:ℝ)) ∧
        γ 0=realLaunch 2 (hReal u) ∧ (∃ t s, γ t≠γ s) ∧
        IsLeast {p : ℝ | 0<p ∧ Periodic γ p} τ ∧
        ∃ U : Set (ℝ × ℝ), IsOpen U ∧ range γ⊆U ∧
          ∀ ψ : ℝ → ℝ × ℝ, ∀ p : ℝ, 0<p → Periodic ψ p →
            IsIntegralCurve ψ (fun _ => physicalField 2 24 1 T S (epsilonQ:ℝ)) →
            range ψ⊆U → range ψ=range γ := by sorry
end SingleResidueQuartic.Finite24

namespace SingleResidueQuartic
/-- The full residue formula, including the default branch, for all inputs. -/
theorem residue_formula {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z₀ : ℂ) : TauCeti.Contour.residue f z₀ =
    haveI : Decidable (CompleteSpace E ∧ MeromorphicAt f z₀ ∧ meromorphicOrderAt f z₀ < 0) :=
      Classical.propDecidable _
    if h : CompleteSpace E ∧ MeromorphicAt f z₀ ∧ meromorphicOrderAt f z₀ < 0 then
      ((-1 - (meromorphicOrderAt f z₀).untop₀).toNat.factorial : ℂ)⁻¹ •
        iteratedDeriv (-1 - (meromorphicOrderAt f z₀).untop₀).toNat
          ((meromorphicOrderAt_ne_top_iff h.2.1).1 h.2.2.ne_top).choose z₀
    else 0 := by sorry
end SingleResidueQuartic
