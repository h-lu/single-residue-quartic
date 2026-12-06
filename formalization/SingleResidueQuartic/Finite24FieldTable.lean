module

public import SingleResidueQuartic.Finite24Exact
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Computable coefficient tables of both real field components

In addition to the rationality and degree theorems of Finite24Exact,
these formulas provide each actual coefficient without an existential
choice of a rational polynomial. The second coordinate of the tables
here is the original physical Y, not u or h.
-/

@[expose] public section
namespace SingleResidueQuartic.Finite24

open SingleResidueQuartic.Lower
open scoped Table
open Table

def qConj (q : QI) : QI := ⟨q.re,-q.im⟩

def conjTable (p : Table) : Table := p.map fun m => ⟨m.x,m.y,qConj m.c⟩

def imagTable (p : Table) : Table := K ⟨0,-1/2⟩*(p-conjTable p)

/-- Second partial derivative in physical Y. -/
def dYTable (p : Table) : Table := p.map fun m => ⟨m.x,m.y-1,(m.y:QI)*m.c⟩

/-- The one-form coefficients E,G of the actual padded field at ε=2⁻⁷⁵⁰. -/
def ETable : Table := STable*conjTable STable*dx H -
    real epsilonQ * imagTable (TTable*conjTable STable*dx Z) +
    real (epsilonQ^2)*Table.X^24

def GTable : Table := STable*conjTable STable*dYTable H -
    real epsilonQ * imagTable (TTable*conjTable STable*dYTable Z)

/-- The real polynomial vector field is (-G,E). Each physical coefficient
can be extracted from these rational tables. -/
def coefficientX (i j : ℕ) : ℚ := -(GTable.coeff i j).re
def coefficientY (i j : ℕ) : ℚ := (ETable.coeff i j).re

noncomputable section

@[simp] theorem toComplex_qConj (q : QI) :
    toComplex (qConj q) = star (toComplex q) := by
  apply Complex.ext <;> simp [qConj]

theorem asPlane_conjTable (p : Table) :
    asPlane (conjTable p) = conjugatePolynomial (asPlane p) := by
  induction p with
  | nil => simp [conjTable,asPlane,conjugatePolynomial]
  | cons m p ih =>
    change evalTerm (MvPolynomial.C.comp toComplex) (MvPolynomial.X 0) (MvPolynomial.X 1)
      ⟨m.x,m.y,qConj m.c⟩ + asPlane (conjTable p) =
      conjugatePolynomial (evalTerm (MvPolynomial.C.comp toComplex) (MvPolynomial.X 0)
        (MvPolynomial.X 1) m+asPlane p)
    rw [ih]
    simp [conjugatePolynomial,evalTerm]

theorem asPlane_imagTable (p : Table) :
    asPlane (imagTable p) = imaginaryPolynomial (asPlane p) := by
  have hc : toComplex (⟨0,-1/2⟩:QI) = 1/(2*Complex.I) := by
    apply Complex.ext <;> norm_num [Complex.div_re,Complex.div_im,Complex.mul_re,
      Complex.mul_im,Complex.normSq_apply]
  unfold imagTable imaginaryPolynomial
  simp only [asPlane,eval_mul,eval_K,eval_sub,RingHom.comp_apply,hc]
  change _ * (asPlane p-asPlane (conjTable p)) = _
  rw [asPlane_conjTable]
  rfl

theorem asPlane_dx (p : Table) :
    asPlane (dx p) = MvPolynomial.pderiv 0 (asPlane p) := by
  induction p with
  | nil => simp [asPlane,dx]
  | cons m p ih =>
    simp only [asPlane,dx,List.map_cons,eval_cons,evalTerm,RingHom.comp_apply,
      map_add,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C,
      MvPolynomial.pderiv_pow,MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (1:Fin 2)≠0),
      zero_mul, mul_zero, zero_add, add_zero, mul_one,
      map_mul,map_natCast] at *
    rw [ih]
    ring

theorem asPlane_dYTable (p : Table) :
    asPlane (dYTable p) = MvPolynomial.pderiv 1 (asPlane p) := by
  induction p with
  | nil => simp [asPlane,dYTable]
  | cons m p ih =>
    simp only [asPlane,dYTable,List.map_cons,eval_cons,evalTerm,RingHom.comp_apply,
      map_add,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_C,
      MvPolynomial.pderiv_pow,MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0:Fin 2)≠1),
      zero_mul, mul_zero, zero_add, add_zero, mul_one,
      map_mul,map_natCast] at *
    rw [ih]
    ring

theorem ETable_exact :
    asPlane ETable = (paddedCoefficients 2 24 1 (epsilonQ:ℂ) T S).1 := by
  unfold ETable paddedCoefficients unpaddedCoefficient baseCoefficient perturbCoefficient
  simp only [eval_add,eval_sub,eval_mul,eval_pow,asPlane,eval_real,
    RingHom.comp_apply,toComplex_real,eval_X,Rat.cast_pow,MvPolynomial.C_1,one_mul]
  change asPlane STable*asPlane (conjTable STable)*asPlane (dx H) -
    MvPolynomial.C (epsilonQ:ℂ)*asPlane (imagTable (TTable*conjTable STable*dx Z)) +
    MvPolynomial.C ((epsilonQ:ℂ)^2)*MvPolynomial.X 0^24 = _
  rw [asPlane_conjTable,asPlane_dx,H_exact,asPlane_imagTable,asPlane_mul,asPlane_mul,
    asPlane_conjTable,asPlane_dx,Z_exact]
  rfl

theorem GTable_exact :
    asPlane GTable = (paddedCoefficients 2 24 1 (epsilonQ:ℂ) T S).2 := by
  unfold GTable paddedCoefficients unpaddedCoefficient baseCoefficient perturbCoefficient
  simp only [eval_sub,eval_mul,asPlane,eval_real,RingHom.comp_apply,toComplex_real,
    MvPolynomial.C_1,one_mul]
  change asPlane STable*asPlane (conjTable STable)*asPlane (dYTable H) -
    MvPolynomial.C (epsilonQ:ℂ)*asPlane (imagTable (TTable*conjTable STable*dYTable Z)) = _
  rw [asPlane_conjTable,asPlane_dYTable,H_exact,asPlane_imagTable,asPlane_mul,asPlane_mul,
    asPlane_conjTable,asPlane_dYTable,Z_exact]
  rfl

/-- Coefficientwise equality to the specialized real field itself. -/
theorem field_coefficient_formulas (i j : ℕ) :
    fieldX.coeff (exponent i j) = (coefficientX i j:ℝ) ∧
      fieldY.coeff (exponent i j) = (coefficientY i j:ℝ) := by
  unfold fieldX fieldY physicalFieldX physicalFieldY
  rw [Complex.ofReal_ratCast, ← GTable_exact, ← ETable_exact]
  simp only [MvPolynomial.coeff_neg,coeff_realPartPolynomial,asPlane_coeff,
    toComplex_re,coefficientX,coefficientY,Rat.cast_neg,and_self]

end
end SingleResidueQuartic.Finite24
