module

import SingleResidueQuartic.Finite24
import Mathlib.Tactic.NormNum

open SingleResidueQuartic SingleResidueQuartic.Lower SingleResidueQuartic.Finite24
open scoped Polynomial

-- Literal parameters, not existential choices of perturbations.
example : R=(15/8:ℚ) ∧ etaQ=1/2^200 ∧ epsilonQ=1/2^750 ∧ widthQ=1/2^68 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

example : etaQ*(1/2^550)=epsilonQ := by decide +kernel

example : S.totalDegree=10 ∧ T.totalDegree=10 ∧
    fieldX.totalDegree≤23 ∧ fieldY.totalDegree=24 :=
  ⟨S_degree,T_degree,fixed_field_degree⟩

example : coefficientY 24 0=epsilonQ^2 := by
  apply (Rat.cast_injective (α:=ℝ))
  rw [← (field_coefficient_formulas 24 0).2,fieldY_top_coefficient,Rat.cast_pow]

example (i j : ℕ) :
    fieldX.coeff (Table.exponent i j)=(coefficientX i j:ℝ) ∧
      fieldY.coeff (Table.exponent i j)=(coefficientY i j:ℝ) :=
  field_coefficient_formulas i j

-- The finite-radii result applies on the actual physical oval.
example {u : ℝ} (hu : |u|≤(widthQ:ℝ)) :
    let z := markRoot (u:ℂ)
    let q := point (energy (u:ℂ)) z
    evalPlane (shearedEnergy 2) q=energy (u:ℂ) ∧
      evalPlane (shearedCoordinate 2) q=z ∧ evalPlane S q=0 ∧
      evalPlane V q≠0 ∧ evalPlane U q/evalPlane V q=Rf (u:ℂ) := by
  dsimp only
  have hm := (marked_on_bracket hu).1
  exact ⟨(point_coordinates _ hm.notCenter).1,(point_coordinates _ hm.notCenter).2,
    (genuine_marked_residue hu).2⟩

example : (1/2^86:ℝ)<realResidue (-(widthQ:ℝ)) ∧
    realResidue (widthQ:ℝ)< -(1/2^86:ℝ) :=
  ⟨residue_left_sign,residue_right_sign⟩

example {u : ℝ} (hu : |u|≤(widthQ:ℝ)) :
    -1/40000<deriv realResidue u ∧ deriv realResidue u < -1/100000 :=
  real_residue_derivative_bounds hu

example {u : ℝ} (hu : |u|≤(widthQ:ℝ)) :
    angularVariation 2 1 T S (hReal u)=2*Real.pi*realResidue u :=
  angularVariation_fixed_eta hu

example : ∃ u : ℝ, |u|<(widthQ:ℝ) ∧ realResidue u=0 ∧ deriv realResidue u≠0 ∧
    ∀ v : ℝ, |v|≤(widthQ:ℝ) → realResidue v=0 → v=u :=
  realResidue_unique_simple_zero

-- Arithmetic only: these are the numerical constants for the *later*
-- analytic/Cauchy step. They assert no finite-ε return or trajectory.
private def lambda : ℚ := 1/2^550
private def lambdaRadius : ℚ := 1/2^180
private def cauchyError : ℚ := 2^130*lambda/(lambdaRadius-lambda)
example : cauchyError<1/2^239 ∧ cauchyError/(1/2^34)<1/2^205 ∧
    cauchyError<1/2^86 ∧ cauchyError/(1/2^34)<1/100000 := by
  decide +kernel
example : 8*lambda*(1/40000+cauchyError/(1/2^34))<1 := by decide +kernel
