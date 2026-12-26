module

public import SingleResidueQuartic.LowerPhysicalDegree
public import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coefficientwise lift of the shifted trace (Lemma 3.1)

Reduce the powers of the horizontal coordinate by the equation H=1.
The physical degree decreases without increasing the degree in the flat
coordinates (X,v). This is a polynomial construction, not a choice
of a representative in a quotient.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open MvPolynomial

/-- The substitution Y=X^b+v; variable 1 of the output means v. -/
def flatten (b : ℕ) : PlanePolynomial →+* PlanePolynomial :=
  eval₂Hom C (Fin.cases (X 0) (fun _ => X 0 ^ b + X 1))

@[simp] theorem flatten_X (b : ℕ) : flatten b (X 0) = X 0 := by
  simp [flatten]

@[simp] theorem flatten_Y (b : ℕ) : flatten b (X 1) = X 0 ^ b + X 1 := by
  change flatten b (X (Fin.succ (0 : Fin 1))) = _
  rw [flatten, eval₂Hom_X', Fin.cases_succ]

@[simp] theorem flatten_C (b : ℕ) (c : ℂ) : flatten b (C c) = C c := by
  simp [flatten]

@[simp] theorem flatten_shear (b : ℕ) : flatten b (shear b) = X 1 := by
  simp [shear]

@[simp] theorem evalPlane_X (x y : ℂ) : evalPlane (X 0) (x,y) = x := by
  simp [evalPlane, planeCoordinates]

@[simp] theorem evalPlane_Y (x y : ℂ) : evalPlane (X 1) (x,y) = y := by
  change eval (planeCoordinates (x,y)) (X (Fin.succ (0 : Fin 1))) = y
  rw [eval_X, planeCoordinates, ContinuousLinearMap.pi_apply, Fin.cases_succ]
  rfl

theorem eval_flatten (b : ℕ) (L : PlanePolynomial) (x v : ℂ) :
    evalPlane (flatten b L) (x,v) = evalPlane L (x,x^b+v) := by
  change ((eval (planeCoordinates (x,v))).comp (flatten b)) L = _
  have eq : (eval (planeCoordinates (x,v))).comp (flatten b) =
      eval (planeCoordinates (x,x^b+v)) := by
    apply ringHom_ext
    · intro c
      simp [flatten]
    · intro i
      rw [RingHom.comp_apply]
      fin_cases i
      · change evalPlane (flatten b (X 0)) (x,v) = evalPlane (X 0) (x,x^b+v)
        rw [flatten_X]
        exact (evalPlane_X x v).trans (evalPlane_X x (x^b+v)).symm
      · change evalPlane (flatten b (X 1)) (x,v) = evalPlane (X 1) (x,x^b+v)
        rw [flatten_Y]
        change eval (planeCoordinates (x,v)) (X 0^b+X 1) = _
        rw [map_add, map_pow]
        change evalPlane (X 0) (x,v)^b + evalPlane (X 1) (x,v) = evalPlane (X 1) (x,x^b+v)
        simp
  rw [eq]
  rfl

private theorem mul_degree {P Q : PlanePolynomial} {d e : ℕ}
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ e) :
    (P*Q).totalDegree ≤ d+e :=
  (totalDegree_mul ..).trans (Nat.add_le_add hP hQ)

private theorem add_degree {P Q : PlanePolynomial} {d : ℕ}
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) :
    (P+Q).totalDegree ≤ d :=
  (totalDegree_add ..).trans (max_le hP hQ)

private theorem sub_degree {P Q : PlanePolynomial} {d : ℕ}
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) :
    (P-Q).totalDegree ≤ d :=
  (totalDegree_sub ..).trans (max_le hP hQ)

private theorem scalar_degree (c : ℂ) {P : PlanePolynomial} {d : ℕ}
    (h : P.totalDegree ≤ d) : (C c * P).totalDegree ≤ d :=
  (totalDegree_mul ..).trans (by simpa only [totalDegree_C, zero_add] using h)

/-- A representative of X^j on H=1, obtained by the paper's
reduction X^{2b}=2YX^b-Y^2-X^2+1. Each recursive index is smaller. -/
def liftPower (b : ℕ) (j : ℕ) : PlanePolynomial :=
  if 2 ≤ b ∧ 2*b ≤ j then
    C 2 * X 1 * liftPower b (j-b) - X 1^2 * liftPower b (j-2*b) -
      liftPower b (j-2*b+2) + liftPower b (j-2*b)
  else X 0^j
termination_by j
decreasing_by all_goals omega

/-- The public recursion equation, for exact evaluation of finite cases
without unfolding the well-founded recursor. -/
theorem liftPower_eq (b j : ℕ) : liftPower b j =
    if 2 ≤ b ∧ 2*b ≤ j then
      C 2 * X 1 * liftPower b (j-b) - X 1^2 * liftPower b (j-2*b) -
        liftPower b (j-2*b+2) + liftPower b (j-2*b)
    else X 0^j := by rw [liftPower]

theorem liftPower_degree {b : ℕ} (hb : 2 ≤ b) (j : ℕ) :
    (liftPower b j).totalDegree ≤ 2*b-2 + j/b := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [liftPower]
    split_ifs with hj
    · have h1 := ih (j-b) (by omega)
      have h2 := ih (j-2*b) (by omega)
      have h3 := ih (j-2*b+2) (by omega)
      have e1 : j/b = (j-b)/b + 1 := by
        conv_lhs => rw [show j = (j-b)+b from by omega]
        rw [Nat.add_div_right _ (by omega)]
      have e2 : j/b = (j-2*b)/b + 2 := by
        conv_lhs => rw [show j = (j-2*b)+2*b from by omega]
        rw [Nat.add_mul_div_right _ _ (by omega)]
      have e3 : (j-2*b+2)/b ≤ j/b := Nat.div_le_div_right (by omega)
      have hY : (X 1 : PlanePolynomial).totalDegree ≤ 1 := by simp
      have hYY : ((X 1 : PlanePolynomial)^2).totalDegree ≤ 2 := by simp
      exact add_degree (sub_degree (sub_degree
        ((mul_degree (scalar_degree 2 hY) h1).trans (by omega))
        ((mul_degree hYY h2).trans (by omega))) (h3.trans (by omega))) (h2.trans (by omega))
    · have hj' : j < 2*b := by omega
      rw [totalDegree_X_pow]
      by_cases h : j ≤ 2*b-2
      · exact h.trans (Nat.le_add_right _ _)
      · have hbj : b ≤ j := by omega
        have hdiv : 1 ≤ j/b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        omega

theorem liftPower_flatDegree {b : ℕ} (hb : 2 ≤ b) (j : ℕ) :
    (flatten b (liftPower b j)).totalDegree ≤ j := by
  have hy : (flatten b (X 1)).totalDegree ≤ b := by
    rw [flatten_Y]
    exact (totalDegree_add ..).trans (by
      rw [totalDegree_X_pow, totalDegree_X]; omega)
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [liftPower]
    split_ifs with hj
    · simp only [map_add, map_sub, map_mul, map_pow, flatten_C]
      have h1 := ih (j-b) (by omega)
      have h2 := ih (j-2*b) (by omega)
      have h3 := ih (j-2*b+2) (by omega)
      have hYY := (totalDegree_pow (flatten b (X 1)) 2).trans (Nat.mul_le_mul_left 2 hy)
      exact add_degree (sub_degree (sub_degree
        ((mul_degree (scalar_degree 2 hy) h1).trans (by omega))
        ((mul_degree hYY h2).trans (by omega))) (h3.trans (by omega))) (h2.trans (by omega))
    · simp

theorem eval_liftPower {b : ℕ} (hb : 2 ≤ b) (j : ℕ) {x y : ℂ}
    (h : x^2 + (y-x^b)^2 = 1) :
    evalPlane (liftPower b j) (x,y) = x^j := by
  have rel : x^(2*b) = 2*y*x^b-y^2-x^2+1 := by
    rw [Nat.mul_comm 2 b, pow_mul]
    linear_combination h
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [liftPower]
    split_ifs with hj
    · change eval (planeCoordinates (x,y)) (_ + _) = _
      simp only [map_add, map_sub, map_mul, eval_C, map_pow]
      change 2 * evalPlane (X 1) (x,y) * evalPlane (liftPower b (j-b)) (x,y) -
        evalPlane (X 1) (x,y)^2 * evalPlane (liftPower b (j-2*b)) (x,y) -
        evalPlane (liftPower b (j-2*b+2)) (x,y) +
        evalPlane (liftPower b (j-2*b)) (x,y) = _
      rw [evalPlane_Y, ih _ (by omega), ih _ (by omega), ih _ (by omega)]
      have h1 : j-b = (j-2*b)+b := by omega
      have h2 : j = (j-2*b)+2*b := by omega
      calc
        _ = x^(j-2*b)*(2*y*x^b-y^2-x^2+1) := by rw [h1, pow_add, pow_add]; ring
        _ = x^j := by rw [← rel, ← pow_add, ← h2]
    · change eval (planeCoordinates (x,y)) (X 0^j) = _
      rw [map_pow]
      exact congrArg (fun z : ℂ => z^j) (evalPlane_X x y)

/-- Lift the first k+1 coefficients, using a bound independent of the
polynomial. The fixed range is important for linearity. -/
def liftHorizontal (b k : ℕ) (p : Polynomial ℂ) : PlanePolynomial :=
  ∑ j ∈ Finset.range (k+1), C (p.coeff j) * liftPower b j

theorem liftHorizontal_degree {b : ℕ} (hb : 2 ≤ b) (k : ℕ) (p : Polynomial ℂ) :
    (liftHorizontal b k p).totalDegree ≤ 2*b-2+k/b := by
  apply totalDegree_finsetSum_le
  intro j hj
  exact scalar_degree _ ((liftPower_degree hb j).trans
    (Nat.add_le_add_left (Nat.div_le_div_right (by simpa using hj)) _))

theorem liftHorizontal_flatDegree {b : ℕ} (hb : 2 ≤ b) (k : ℕ) (p : Polynomial ℂ) :
    (flatten b (liftHorizontal b k p)).totalDegree ≤ k := by
  rw [liftHorizontal, map_sum]
  apply totalDegree_finsetSum_le
  intro j hj
  simp only [map_mul, flatten_C]
  exact scalar_degree _ ((liftPower_flatDegree hb j).trans (by simpa using hj))

theorem eval_liftHorizontal {b : ℕ} (hb : 2 ≤ b) {k : ℕ} {p : Polynomial ℂ}
    (hp : p.natDegree ≤ k) {x y : ℂ} (h : x^2 + (y-x^b)^2 = 1) :
    evalPlane (liftHorizontal b k p) (x,y) = p.eval x := by
  change eval (planeCoordinates (x,y)) (liftHorizontal b k p) = _
  rw [liftHorizontal, map_sum]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (n := k+1) (by omega)]
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul, eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [show eval (planeCoordinates (x,y)) (liftPower b j) = _ from eval_liftPower hb j h]

/-- Remainders of (X+c v)^k modulo v²=1−X², written as f(X)+v g(X).
Here c will be i or −i. -/
def splitPower (c : ℂ) : ℕ → Polynomial ℂ × Polynomial ℂ
  | 0 => (1, 0)
  | k+1 => let (f,g) := splitPower c k
           (Polynomial.X*f + Polynomial.C c*(1-Polynomial.X^2)*g,
            Polynomial.X*g + Polynomial.C c*f)

theorem splitPower_degrees (c : ℂ) (k : ℕ) :
    (splitPower c k).1.natDegree ≤ k ∧ (splitPower c k).2.natDegree ≤ k-1 := by
  induction k with
  | zero => simp [splitPower]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [splitPower, mul_one, mul_zero, add_zero, zero_add]
      simp
    | succ k =>
      obtain ⟨hf,hg⟩ := ih
      change (Polynomial.X*(splitPower c (k+1)).1 +
        Polynomial.C c*(1-Polynomial.X^2)*(splitPower c (k+1)).2).natDegree ≤ k+2 ∧
        (Polynomial.X*(splitPower c (k+1)).2 +
          Polynomial.C c*(splitPower c (k+1)).1).natDegree ≤ k+1
      have hs : (1-Polynomial.X^2 : Polynomial ℂ).natDegree ≤ 2 :=
        (Polynomial.natDegree_sub_le ..).trans (by simp)
      have hd := Polynomial.natDegree_C_mul_le c (1-Polynomial.X^2)
      have hx : (Polynomial.X : Polynomial ℂ).natDegree ≤ 1 := by simp
      have hxf := Polynomial.natDegree_mul_le_of_le hx hf
      have hxg := Polynomial.natDegree_mul_le_of_le hx hg
      have hcg := Polynomial.natDegree_mul_le_of_le (hd.trans hs) hg
      exact ⟨Polynomial.natDegree_add_le_of_degree_le (hxf.trans (by omega)) (hcg.trans (by omega)),
        Polynomial.natDegree_add_le_of_degree_le (hxg.trans (by omega))
          ((Polynomial.natDegree_C_mul_le ..).trans hf)⟩

theorem eval_splitPower (c : ℂ) (k : ℕ) {x v : ℂ} (h : x^2+v^2=1) :
    (splitPower c k).1.eval x + v*(splitPower c k).2.eval x = (x+c*v)^k := by
  induction k with
  | zero => simp [splitPower]
  | succ k ih =>
    simp only [splitPower, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, pow_succ]
    rw [← ih]
    linear_combination -c * (splitPower c k).2.eval x * h

/-- Lift the two univariate remainders separately, then put back the shear. -/
def liftCirclePower (b : ℕ) (c : ℂ) (k : ℕ) : PlanePolynomial :=
  if k=0 then 1 else
    liftHorizontal b k (splitPower c k).1 +
      shear b * liftHorizontal b (k-1) (splitPower c k).2

theorem liftCirclePower_degree {b : ℕ} (hb : 2 ≤ b) (c : ℂ) (k : ℕ) :
    (liftCirclePower b c k).totalDegree ≤ 3*b + k/b := by
  unfold liftCirclePower
  split_ifs with hk
  · simp
  · have d1 := liftHorizontal_degree hb k (splitPower c k).1
    have d2 := liftHorizontal_degree hb (k-1) (splitPower c k).2
    have hd : (shear b).totalDegree ≤ b := by
      exact (totalDegree_sub ..).trans (by rw [totalDegree_X, totalDegree_X_pow]; omega)
    have divle : (k-1)/b ≤ k/b := Nat.div_le_div_right (Nat.sub_le ..)
    exact add_degree (d1.trans (by omega)) ((mul_degree hd d2).trans (by omega))

theorem liftCirclePower_flatDegree {b : ℕ} (hb : 2 ≤ b) (c : ℂ) (k : ℕ) :
    (flatten b (liftCirclePower b c k)).totalDegree ≤ k := by
  unfold liftCirclePower
  split_ifs with hk
  · simp
  · simp only [map_add, map_mul, flatten_shear]
    exact add_degree (liftHorizontal_flatDegree hb ..)
      ((mul_degree (show (X 1 : PlanePolynomial).totalDegree ≤ 1 by simp)
        (liftHorizontal_flatDegree hb (k-1) (splitPower c k).2)).trans (by omega))

theorem eval_liftCirclePower {b : ℕ} (hb : 2 ≤ b) (c : ℂ) (k : ℕ) {x y : ℂ}
    (h : x^2+(y-x^b)^2=1) :
    evalPlane (liftCirclePower b c k) (x,y) = (x+c*(y-x^b))^k := by
  unfold liftCirclePower
  split_ifs with hk
  · simp [hk, evalPlane]
  · change eval (planeCoordinates (x,y)) (_+_) = _
    rw [map_add, map_mul]
    change evalPlane (liftHorizontal b k (splitPower c k).1) (x,y) +
      evalPlane (shear b) (x,y)*evalPlane (liftHorizontal b (k-1) (splitPower c k).2) (x,y) = _
    rw [eval_liftHorizontal hb (splitPower_degrees c k).1 h,
      eval_liftHorizontal hb (splitPower_degrees c k).2 h]
    have hv : evalPlane (shear b) (x,y) = y-x^b := by
      unfold shear
      change eval (planeCoordinates (x,y)) (_-_) = _
      rw [map_sub, map_pow]
      exact congrArg₂ (· - ·) (evalPlane_Y x y) (congrArg (· ^ b) (evalPlane_X x y))
    rw [hv]
    exact eval_splitPower c k h

/-- The j-th basis trace after the common shift Z^(-m). -/
def shiftedBasis (b m j : ℕ) : PlanePolynomial :=
  if m ≤ j then liftCirclePower b Complex.I (j-m)
  else liftCirclePower b (-Complex.I) (m-j)

theorem shiftedBasis_degree {b : ℕ} (hb : 2 ≤ b) {m j : ℕ} (hj : j ≤ 2*m) :
    (shiftedBasis b m j).totalDegree ≤ 3*b + m/b := by
  unfold shiftedBasis
  split_ifs <;> exact (liftCirclePower_degree hb ..).trans
    (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _)

theorem shiftedBasis_flatDegree {b : ℕ} (hb : 2 ≤ b) {m j : ℕ} (hj : j ≤ 2*m) :
    (flatten b (shiftedBasis b m j)).totalDegree ≤ m := by
  unfold shiftedBasis
  split_ifs <;> exact (liftCirclePower_flatDegree hb ..).trans (by omega)

theorem eval_shiftedBasis {b : ℕ} (hb : 2 ≤ b) (m j : ℕ) {x y : ℂ}
    (h : x^2+(y-x^b)^2=1) :
    (x+Complex.I*(y-x^b))^m * evalPlane (shiftedBasis b m j) (x,y) =
      (x+Complex.I*(y-x^b))^j := by
  let z := x+Complex.I*(y-x^b)
  have hunit : z*(x-Complex.I*(y-x^b))=1 := by
    dsimp [z]
    linear_combination h - Complex.I_sq*(y-x^b)^2
  unfold shiftedBasis
  split_ifs with hj
  · rw [eval_liftCirclePower hb _ _ h]
    change z^m*z^(j-m)=z^j
    rw [← pow_add, Nat.add_sub_of_le hj]
  · rw [eval_liftCirclePower hb _ _ h]
    have hm : m=j+(m-j) := by omega
    calc
      _ = z^j * (z^(m-j) * (x-Complex.I*(y-x^b))^(m-j)) := by
        rw [show x + -Complex.I*(y-x^b) = x-Complex.I*(y-x^b) by ring,
          show x+Complex.I*(y-x^b)=z by rfl]
        nth_rw 1 [hm]
        rw [pow_add]
        ring
      _ = z^j := by rw [← mul_pow, hunit, one_pow, mul_one]

/-- The concrete lift of a polynomial p after multiplying its unit-circle
trace by Z^(-m). Only the coefficients 0 through 2m enter the linear map. -/
def shiftedLift (b m : ℕ) (p : Polynomial ℂ) : PlanePolynomial :=
  ∑ j ∈ Finset.range (2*m+1), C (p.coeff j)*shiftedBasis b m j

theorem shiftedLift_add (b m : ℕ) (p q : Polynomial ℂ) :
    shiftedLift b m (p+q) = shiftedLift b m p + shiftedLift b m q := by
  simp [shiftedLift, add_mul, Finset.sum_add_distrib]

theorem shiftedLift_C_mul (b m : ℕ) (t : ℂ) (p : Polynomial ℂ) :
    shiftedLift b m (Polynomial.C t*p) = C t*shiftedLift b m p := by
  simp [shiftedLift, Polynomial.coeff_C_mul, map_mul, mul_assoc, Finset.mul_sum]

theorem shiftedLift_degree {b : ℕ} (hb : 2 ≤ b) (m : ℕ) (p : Polynomial ℂ) :
    (shiftedLift b m p).totalDegree ≤ 3*b+m/b := by
  apply totalDegree_finsetSum_le
  intro j hj
  exact scalar_degree _ (shiftedBasis_degree hb (by simpa using hj))

theorem shiftedLift_flatDegree {b : ℕ} (hb : 2 ≤ b) (m : ℕ) (p : Polynomial ℂ) :
    (flatten b (shiftedLift b m p)).totalDegree ≤ m := by
  rw [shiftedLift, map_sum]
  apply totalDegree_finsetSum_le
  intro j hj
  simp only [map_mul, flatten_C]
  exact scalar_degree _ (shiftedBasis_flatDegree hb (by simpa using hj))

/-- Exact unit-fiber identity, with the prescribed common clearing factor.
The degree hypothesis rules out truncation of the input. -/
theorem eval_shiftedLift {b m : ℕ} (hb : 2 ≤ b) {p : Polynomial ℂ} (hp : p.natDegree ≤ 2*m)
    {x y : ℂ} (h : x^2+(y-x^b)^2=1) :
    (x+Complex.I*(y-x^b))^m * evalPlane (shiftedLift b m p) (x,y) =
      p.eval (x+Complex.I*(y-x^b)) := by
  change _ * eval (planeCoordinates (x,y)) _ = _
  rw [shiftedLift, map_sum, Finset.mul_sum]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (n := 2*m+1) (by omega)]
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul, eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  change _ * (p.coeff j * evalPlane (shiftedBasis b m j) (x,y)) = _
  rw [mul_left_comm, eval_shiftedBasis hb m j h]

/-- The exact shifted Laurent trace, not an unshifted representative. -/
theorem eval_shiftedLift_div {b m : ℕ} (hb : 2 ≤ b) {p : Polynomial ℂ}
    (hp : p.natDegree ≤ 2*m) {x y : ℂ} (h : x^2+(y-x^b)^2=1) :
    let z := x+Complex.I*(y-x^b)
    evalPlane (shiftedLift b m p) (x,y) = p.eval z / z^m := by
  dsimp only
  have hu : (x+Complex.I*(y-x^b))*(x-Complex.I*(y-x^b))=1 := by
    linear_combination h - Complex.I_sq*(y-x^b)^2
  have hz : x+Complex.I*(y-x^b) ≠ 0 := by
    intro he
    rw [he,zero_mul] at hu
    exact zero_ne_one hu
  apply (eq_div_iff (pow_ne_zero m hz)).mpr
  rw [mul_comm,eval_shiftedLift hb hp h]

/-- The sharper physical degree estimate of Lemma 3.1 (also valid for zero bandwidth). -/
theorem shiftedLift_degree_sharp {b m : ℕ} (hb : 2 ≤ b) (p : Polynomial ℂ) :
    (shiftedLift b m p).totalDegree ≤ 2*b-2 + max (m/b) (b+(m-1)/b) := by
  have hpower (c : ℂ) {k : ℕ} (hk : k ≤ m) :
      (liftCirclePower b c k).totalDegree ≤ 2*b-2 + max (m/b) (b+(m-1)/b) := by
    unfold liftCirclePower
    split_ifs
    · simp
    · have h₀ := liftHorizontal_degree hb k (splitPower c k).1
      have h₁ := liftHorizontal_degree hb (k-1) (splitPower c k).2
      have hv : (shear b).totalDegree ≤ b := by
        exact (totalDegree_sub ..).trans (by rw [totalDegree_X, totalDegree_X_pow]; omega)
      have d₀ : k/b ≤ m/b := Nat.div_le_div_right hk
      have d₁ : (k-1)/b ≤ (m-1)/b := Nat.div_le_div_right (Nat.sub_le_sub_right hk 1)
      exact add_degree (h₀.trans (by omega)) ((mul_degree hv h₁).trans (by omega))
  apply totalDegree_finsetSum_le
  intro j hj
  have hj' : j ≤ 2*m := by simpa using hj
  apply scalar_degree
  unfold shiftedBasis
  split_ifs <;> exact hpower _ (by omega)

end SingleResidueQuartic.Lower
