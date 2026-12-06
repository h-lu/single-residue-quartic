module

public import SingleResidueQuartic.Finite24Exact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Unscaled cleared restrictions for the fixed physical polynomials

The second coordinate of each cleared table is initially h; it is then
replaced by the literal energy 1+2⁻²⁰⁰(1/2+u).
No square-root normalization (and no implicit extra radius factor) appears
in the coefficient tables or in the residue A_f/(B_f)_Z.
-/

@[expose] public section

namespace SingleResidueQuartic.Finite24

open SingleResidueQuartic.Lower
open Table
open scoped Table Polynomial

/-- Express a polynomial table in the flat (X,v) coordinates. -/
def flatTable (p : Table) : Table := comp p Table.X (Table.X^2+Table.Y)

/-- The exact flat degree check for a collected coefficient table. -/
def FlatCap (p : Table) (m : ℕ) : Prop :=
  ∀ q ∈ p, q.c = 0 ∨ q.x+q.y ≤ m

private theorem flatCap_of_all {p : Table} {m : ℕ}
    (h : p.all (fun q => decide (q.c=0 ∨ q.x+q.y ≤ m)) = true) : FlatCap p m := by
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp h q hq)

/-- Clear a single monomial by Z^6, after substituting
X=(Z²+h)/(2Z), v=(Z²-h)/(2iZ). -/
def clearTerm (m : Term) : Table :=
  K m.c * Table.X^(6-(m.x+m.y)) *
    (real (1/2)*(Table.X^2+Table.Y))^m.x *
    (K ⟨0,-1/2⟩*(Table.X^2-Table.Y))^m.y

def clearFlat (p : Table) : Table := sumTables (p.map clearTerm)
def clearLift (p : Table) : Table := clearFlat (flatTable (traceLift p))

def timeTable : Table := real (1/2) + Table.Y
def energyTable : Table := real 1 + real etaQ * timeTable

def fiberTable (p₀ p₁ : Table) : Table :=
  comp (clearLift p₀) Table.X energyTable +
    timeTable * comp (clearLift p₁) Table.X energyTable

def Bf : Table := fiberTable B0 B1
def Af : Table := fiberTable A0 A1

/-- The reference polynomial is evaluated at h=1 and t=1/2, not finite η. -/
def Bmid : Table := B0 + real (1/2)*B1

noncomputable section

def energy (u : ℂ) : ℂ := 1+(etaQ : ℂ)*(1/2+u)
def unscaledX (h z : ℂ) : ℂ := (z^2+h)/(2*z)
def unscaledV (h z : ℂ) : ℂ := (z^2-h)/(2*Complex.I*z)
def point (h z : ℂ) : Plane := (unscaledX h z, unscaledX h z^2+unscaledV h z)

theorem point_coordinates (h : ℂ) {z : ℂ} (hz : z ≠ 0) :
    evalPlane (shearedEnergy 2) (point h z) = h ∧
      evalPlane (shearedCoordinate 2) (point h z) = z := by
  simp only [point, eval_energy, eval_coordinate, add_sub_cancel_left]
  constructor
  · unfold unscaledX unscaledV
    field_simp
    linear_combination (z^2-h)^2 * Complex.I_sq
  · unfold unscaledX unscaledV
    field_simp
    ring

theorem eval_asPlane_at (p : Table) (x y : ℂ) :
    evalPlane (asPlane p) (x,y) = eval toComplex x y p := by
  change MvPolynomial.eval (planeCoordinates (x,y)) _ = _
  rw [asPlane, map_eval]
  have he : (MvPolynomial.eval (planeCoordinates (x,y))).comp (MvPolynomial.C.comp toComplex) =
      toComplex := by
    ext q
    simp
  rw [he]
  change eval toComplex (evalPlane (MvPolynomial.X 0) (x,y))
    (evalPlane (MvPolynomial.X 1) (x,y)) p = _
  simp

private theorem const_neg_i_half : toComplex (⟨0,-1/2⟩ : QI) = 1/(2*Complex.I) := by
  apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.mul_re,
    Complex.mul_im, Complex.normSq_apply]

private theorem eval_clearTerm (h : ℂ) {z : ℂ} (hz : z ≠ 0) (m : Term)
    (hm : m.c=0 ∨ m.x+m.y ≤ 6) :
    eval toComplex z h (clearTerm m) =
      z^6 * evalTerm toComplex (unscaledX h z) (unscaledV h z) m := by
  simp only [clearTerm, eval_mul, eval_pow, eval_K, eval_X, eval_Y, eval_real,
    toComplex_real, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, eval_add, eval_sub,
    const_neg_i_half, evalTerm]
  rcases hm with hzero | hdeg
  · simp [hzero]
  have hx : 1/2*(z^2+h) = z*unscaledX h z := by
    unfold unscaledX
    field_simp
  have hv : 1/(2*Complex.I)*(z^2-h) = z*unscaledV h z := by
    unfold unscaledV
    field_simp
  rw [hx, hv, mul_pow, mul_pow]
  calc
    _ = z^(6-(m.x+m.y)+m.x+m.y) * (toComplex m.c *
      unscaledX h z^m.x * unscaledV h z^m.y) := by
        simp only [pow_add]
        ring
    _ = _ := by rw [show 6-(m.x+m.y)+m.x+m.y=6 by omega]

theorem eval_clearFlat (p : Table) (hp : FlatCap p 6) (h : ℂ) {z : ℂ} (hz : z ≠ 0) :
    eval toComplex z h (clearFlat p) =
      z^6 * eval toComplex (unscaledX h z) (unscaledV h z) p := by
  induction p with
  | nil => simp [clearFlat, sumTables]
  | cons m p ih =>
    have hm := hp m (by simp)
    have hp' : FlatCap p 6 := fun q hq => hp q (by simp [hq])
    change eval toComplex z h (sumTables (clearTerm m :: p.map clearTerm)) = _
    rw [eval_sumTables]
    simp only [List.map_cons, List.sum_cons, eval_cons]
    rw [← eval_sumTables, ← clearFlat, eval_clearTerm h hz _ hm, ih hp', mul_add]

theorem eval_clearLift (p : Table) (hp : FlatCap (flatTable (traceLift p)) 6)
    (h : ℂ) {z : ℂ} (hz : z ≠ 0) :
    eval toComplex z h (clearLift p) =
      z^6 * evalPlane (shiftedLift 2 6 (asPoly p)) (point h z) := by
  rw [clearLift, eval_clearFlat _ hp h hz, ← traceLift_exact, point, eval_asPlane_at]
  simp [flatTable]

/-- With auxiliary t kept independent during lifting, the energy substitution
on each nonpunctured physical fiber is exactly t=1/2+u. -/
theorem eval_fiberTable (p₀ p₁ : Table)
    (h₀ : FlatCap (flatTable (traceLift p₀)) 6)
    (h₁ : FlatCap (flatTable (traceLift p₁)) 6) (u : ℂ) {z : ℂ} (hz : z ≠ 0) :
    eval toComplex z u (fiberTable p₀ p₁) =
      z^6 * evalPlane (asPlane (specialize p₀ p₁)) (point (energy u) z) := by
  simp only [fiberTable, eval_add, eval_mul, eval_comp, eval_X]
  have ht : eval toComplex z u timeTable = 1/2+u := by simp [timeTable]
  have hh : eval toComplex z u energyTable = energy u := by
    simp only [energyTable, eval_add, eval_mul, eval_real, toComplex_real, Rat.cast_one, ht, energy]
  rw [hh, ht, eval_clearLift p₀ h₀ _ hz, eval_clearLift p₁ h₁ _ hz,
    specialize_exact, liftedAffine, affineEnergySubstitution]
  change _ = z^6 * MvPolynomial.eval (planeCoordinates (point (energy u) z)) _
  simp only [map_add, map_mul, map_sub, MvPolynomial.eval_C, map_one]
  change _ = z^6*(evalPlane (shiftedLift 2 6 (asPoly p₀)) (point (energy u) z) +
    (etaQ : ℂ)⁻¹*(evalPlane (shearedEnergy 2) (point (energy u) z)-1)*
      evalPlane (shiftedLift 2 6 (asPoly p₁)) (point (energy u) z))
  rw [(point_coordinates (energy u) hz).1]
  have he : (etaQ : ℂ) ≠ 0 := by norm_num [etaQ]
  unfold energy
  field_simp
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem B0_flatCap : FlatCap (flatTable (traceLift B0)) 6 := by
  apply flatCap_of_all
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem B1_flatCap : FlatCap (flatTable (traceLift B1)) 6 := by
  apply flatCap_of_all
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem A0_flatCap : FlatCap (flatTable (traceLift A0)) 6 := by
  apply flatCap_of_all
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem A1_flatCap : FlatCap (flatTable (traceLift A1)) 6 := by
  apply flatCap_of_all
  decide +kernel

theorem Bf_exact (u : ℂ) {z : ℂ} (hz : z ≠ 0) :
    eval toComplex z u Bf = z^6 * evalPlane S (point (energy u) z) :=
  eval_fiberTable B0 B1 B0_flatCap B1_flatCap u hz

theorem Af_exact (u : ℂ) {z : ℂ} (hz : z ≠ 0) :
    eval toComplex z u Af = z^6 * evalPlane T (point (energy u) z) :=
  eval_fiberTable A0 A1 A0_flatCap A1_flatCap u hz

theorem Bmid_exact (z : ℂ) :
    eval toComplex z 1 Bmid = (circleDenominator 2 R (1/2)).eval z := by
  rw [B_input]
  simp [Bmid]

end
end SingleResidueQuartic.Finite24
