module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Exact coefficient tables for the fixed certificate

The coefficient type is Mathlib's quadratic algebra ℚ[i]. A table is a
finite list of monomials in two variables, with equal exponents collected
by rational addition. Evaluation in any commutative ring receiving ℚ[i]
is proved to commute with each table operation. The certificate uses
kernel reduction of rational arithmetic, not floating point or native
decision procedures.
-/

@[expose] public section

namespace SingleResidueQuartic.Finite24

abbrev QI := QuadraticAlgebra ℚ (-1) 0

/-- Exact embedding of the two rational coordinates into ℂ. -/
noncomputable def toComplex : QI →+* ℂ where
  toFun q := ⟨(q.re : ℝ), (q.im : ℝ)⟩
  map_zero' := by apply Complex.ext <;> simp
  map_one' := by apply Complex.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' q r := by apply Complex.ext <;> simp
  map_mul' q r := by
    apply Complex.ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Complex.mul_re,
      Complex.mul_im]; ring

@[simp] theorem toComplex_re (q : QI) : (toComplex q).re = (q.re : ℝ) := rfl
@[simp] theorem toComplex_im (q : QI) : (toComplex q).im = (q.im : ℝ) := rfl
@[simp] theorem toComplex_real (q : ℚ) : toComplex (.C q) = (q : ℂ) := by
  apply Complex.ext <;> simp

def qi : QI := ⟨0, 1⟩

@[simp] theorem toComplex_i : toComplex qi = Complex.I := by
  apply Complex.ext <;> simp [qi]

@[simp] theorem toComplex_injective : Function.Injective toComplex := by
  intro a b h
  ext
  · exact_mod_cast (show (a.re : ℝ) = (b.re : ℝ) from congrArg Complex.re h)
  · exact_mod_cast (show (a.im : ℝ) = (b.im : ℝ) from congrArg Complex.im h)

/-- Each entry stores exponents and a Gaussian-rational coefficient. -/
structure Term where
  x : ℕ
  y : ℕ
  c : QI
  deriving DecidableEq

abbrev Table := List Term

namespace Table

def K (c : QI) : Table := [⟨0, 0, c⟩]
def real (q : ℚ) : Table := K (.C q)
def X : Table := [⟨1, 0, 1⟩]
def Y : Table := [⟨0, 1, 1⟩]

/-- Put a monomial into a collected list. Zero coefficients may remain;
they will not contribute to any evaluation or majorant. -/
def insert (m : Term) : Table → Table
  | [] => [m]
  | n :: ns =>
    if m.x = n.x ∧ m.y = n.y then ⟨n.x, n.y, m.c + n.c⟩ :: ns
    else n :: insert m ns

def collect (p : Table) : Table := p.foldr insert []

def add (p q : Table) : Table := collect (p ++ q)
def neg (p : Table) : Table := p.map fun m => ⟨m.x, m.y, -m.c⟩
def sub (p q : Table) : Table := add p (neg q)
def mul (p q : Table) : Table :=
  collect (p.flatMap fun m => q.map fun n => ⟨m.x+n.x, m.y+n.y, m.c*n.c⟩)
def pow (p : Table) : ℕ → Table
  | 0 => K 1
  | n+1 => mul (pow p n) p

scoped instance : Add Table := ⟨add⟩
scoped instance : Neg Table := ⟨neg⟩
scoped instance : Sub Table := ⟨sub⟩
scoped instance : Mul Table := ⟨mul⟩
scoped instance : Pow Table ℕ := ⟨pow⟩

open scoped Table

variable {A : Type*} [CommRing A] (f : QI →+* A) (x y : A)

def evalTerm (m : Term) : A := f m.c * x^m.x * y^m.y

def eval (p : Table) : A := (p.map (evalTerm f x y)).sum

@[simp] theorem eval_nil : eval f x y [] = 0 := rfl

@[simp] theorem eval_cons (m : Term) (p : Table) :
    eval f x y (m::p) = evalTerm f x y m + eval f x y p := rfl

@[simp] theorem eval_K (c : QI) : eval f x y (K c) = f c := by
  simp [K, evalTerm]

@[simp] theorem eval_real (q : ℚ) : eval f x y (real q) = f (.C q) := eval_K f x y _

@[simp] theorem eval_X : eval f x y X = x := by simp [X, evalTerm]

@[simp] theorem eval_Y : eval f x y Y = y := by simp [Y, evalTerm]

theorem eval_append (p q : Table) :
    eval f x y (p ++ q) = eval f x y p + eval f x y q := by
  simp [eval]

theorem eval_insert (m : Term) (p : Table) :
    eval f x y (insert m p) = evalTerm f x y m + eval f x y p := by
  induction p with
  | nil => simp [insert]
  | cons n ns ih =>
    simp only [insert]
    split_ifs with h
    · rcases h with ⟨hx, hy⟩
      simp [evalTerm, hx, hy, add_mul, add_assoc]
    · simp only [eval_cons, ih]
      abel

@[simp] theorem eval_collect (p : Table) : eval f x y (collect p) = eval f x y p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    change eval f x y (insert m (collect p)) = _
    rw [eval_insert, ih, eval_cons]

@[simp] theorem eval_add (p q : Table) : eval f x y (p+q) = eval f x y p + eval f x y q := by
  change eval f x y (collect (p++q)) = _
  rw [eval_collect, eval_append]

@[simp] theorem eval_neg (p : Table) : eval f x y (-p) = -eval f x y p := by
  induction p with
  | nil => simp; rfl
  | cons m p ih =>
    change eval f x y (⟨m.x,m.y,-m.c⟩ :: neg p) = _
    simp [eval_cons, evalTerm, show eval f x y (neg p) = -eval f x y p from ih, add_comm]

@[simp] theorem eval_sub (p q : Table) : eval f x y (p-q) = eval f x y p - eval f x y q := by
  change eval f x y (p+(-q)) = _
  rw [eval_add, eval_neg, sub_eq_add_neg]

private theorem eval_mulTerm (m : Term) (p : Table) :
    eval f x y (p.map fun n => ⟨m.x+n.x,m.y+n.y,m.c*n.c⟩) =
      evalTerm f x y m * eval f x y p := by
  induction p with
  | nil => simp
  | cons n ns ih =>
    simp only [List.map_cons, eval_cons, ih, evalTerm, map_mul, pow_add]
    ring

@[simp] theorem eval_mul (p q : Table) : eval f x y (p*q) = eval f x y p * eval f x y q := by
  change eval f x y (collect _) = _
  rw [eval_collect]
  induction p with
  | nil => simp
  | cons m p ih =>
    rw [List.flatMap_cons, eval_append, eval_mulTerm, ih, eval_cons, add_mul]

@[simp] theorem eval_pow (p : Table) (n : ℕ) : eval f x y (p^n) = (eval f x y p)^n := by
  induction n with
  | zero => change eval f x y (K 1) = _; simp
  | succ n ih => change eval f x y (p^n*p) = _; rw [eval_mul, ih, pow_succ]

/-- Coefficient of x^i y^j (also works if the list is not collected). -/
def coeff (p : Table) (i j : ℕ) : QI :=
  (p.map fun m => if m.x=i ∧ m.y=j then m.c else 0).sum

/-- Derivative in the first variable. -/
def dx (p : Table) : Table :=
  p.map fun m => ⟨m.x-1, m.y, (m.x : QI)*m.c⟩

/-- Substitute tables for the first and second variable. -/
def comp (p a b : Table) : Table :=
  p.foldr (fun m q => K m.c * a^m.x * b^m.y + q) []

@[simp] theorem eval_comp (p a b : Table) :
    eval f x y (comp p a b) = eval f (eval f x y a) (eval f x y b) p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    change eval f x y (K m.c * a^m.x * b^m.y + comp p a b) = _
    simp [ih, evalTerm]

/-- The univariate polynomial obtained when the second variable is one. -/
noncomputable def asPoly (p : Table) : Polynomial ℂ :=
  eval (Polynomial.C.comp toComplex) Polynomial.X 1 p

@[simp] theorem eval_asPoly (p : Table) (z : ℂ) :
    (asPoly p).eval z = eval toComplex z 1 p := by
  induction p with
  | nil => simp [asPoly]
  | cons m p ih =>
    change Polynomial.eval z (evalTerm (Polynomial.C.comp toComplex) Polynomial.X 1 m + asPoly p) = _
    simp [evalTerm, ih]

theorem derivative_asPoly (p : Table) : (asPoly p).derivative = asPoly (dx p) := by
  induction p with
  | nil => simp [asPoly, dx]
  | cons m p ih =>
    have hc : (Polynomial.C.comp toComplex) ((m.x : QI) * m.c) =
        (m.x : Polynomial ℂ) * (Polynomial.C.comp toComplex) m.c := by simp
    simp only [asPoly, dx, List.map_cons, eval_cons, evalTerm, one_pow, mul_one,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      RingHom.comp_apply, zero_mul, zero_add, Polynomial.derivative_X_pow] at *
    rw [ih, hc, Polynomial.C_eq_natCast]
    ring

variable {A B : Type*} [CommRing A] [CommRing B]

theorem map_eval (f : QI →+* A) (g : A →+* B) (x y : A) (p : Table) :
    g (eval f x y p) = eval (g.comp f) (g x) (g y) p := by
  induction p with
  | nil => simp
  | cons m p ih => simp [evalTerm, ih]

/-- Exact sum over a fixed list of tables. -/
def sumTables (ps : List Table) : Table := collect ps.flatten

theorem eval_sumTables (f : QI →+* A) (x y : A) (ps : List Table) :
    eval f x y (sumTables ps) = (ps.map (eval f x y)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [sumTables, eval_collect, List.flatten_cons, eval_append, List.map_cons, List.sum_cons]
    simpa only [sumTables, eval_collect] using congrArg (eval f x y p + ·) ih

def sumRange (n : ℕ) (p : ℕ → Table) : Table := sumTables ((List.range n).map p)

@[simp] theorem eval_sumRange (f : QI →+* A) (x y : A) (n : ℕ) (p : ℕ → Table) :
    eval f x y (sumRange n p) = ∑ j ∈ Finset.range n, eval f x y (p j) := by
  rw [sumRange, eval_sumTables, List.map_map]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

/-- The univariate coefficient, after setting the second variable to one. -/
def coeffX (p : Table) (i : ℕ) : QI := (p.map fun m => if m.x=i then m.c else 0).sum

@[simp] theorem asPoly_coeff (p : Table) (i : ℕ) :
    (asPoly p).coeff i = toComplex (coeffX p i) := by
  induction p with
  | nil => simp [asPoly, coeffX]
  | cons m p ih =>
    change (evalTerm (Polynomial.C.comp toComplex) Polynomial.X 1 m + asPoly p).coeff i = _
    simp only [evalTerm, RingHom.comp_apply, one_pow, mul_one, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X_pow, ih, coeffX, List.map_cons, List.sum_cons, map_add]
    by_cases h : m.x = i
    · simp [h]
    · simp [h, Ne.symm h]

/-- Use identical evaluation semantics for the physical polynomial. -/
noncomputable def asPlane (p : Table) : MvPolynomial (Fin 2) ℂ :=
  eval (MvPolynomial.C.comp toComplex) (MvPolynomial.X 0) (MvPolynomial.X 1) p

noncomputable def exponent (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem exponent_X (i j : ℕ) : exponent i j 0 = i := by
  simp [exponent]

@[simp] theorem exponent_Y (i j : ℕ) : exponent i j 1 = j := by
  simp [exponent]

theorem exponent_eq_iff (i j k l : ℕ) :
    exponent i j = exponent k l ↔ i=k ∧ j=l := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun e : Fin 2 →₀ ℕ => e 0) h,
      by simpa using congrArg (fun e : Fin 2 →₀ ℕ => e 1) h⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem evalTerm_plane (m : Term) :
    evalTerm (MvPolynomial.C.comp toComplex) (MvPolynomial.X 0) (MvPolynomial.X 1) m =
      MvPolynomial.monomial (exponent m.x m.y) (toComplex m.c) := by
  rw [exponent, MvPolynomial.monomial_add_single, ← MvPolynomial.C_mul_X_pow_eq_monomial]
  rfl

@[simp] theorem asPlane_coeff (p : Table) (i j : ℕ) :
    (asPlane p).coeff (exponent i j) = toComplex (coeff p i j) := by
  classical
  induction p with
  | nil => simp [asPlane, coeff]
  | cons m p ih =>
    change (evalTerm (MvPolynomial.C.comp toComplex) (MvPolynomial.X 0) (MvPolynomial.X 1) m +
      asPlane p).coeff (exponent i j) = _
    simp only [evalTerm_plane, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
      exponent_eq_iff, ih, coeff, List.map_cons, List.sum_cons, map_add]
    split_ifs <;> simp

end Table
end SingleResidueQuartic.Finite24
