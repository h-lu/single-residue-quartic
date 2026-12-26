module

public import SingleResidueQuartic.Finite24Balls
public import SingleResidueQuartic.Finite24Jacobian
import SingleResidueQuartic.LowerDiskTransfer
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Analytic readout of the finite marked root

Once a disk mark is verified, reuse the pinned implicit-root theorem.
The computed differentiated quotient is proved to be the derivative of
the actual branch, including at each bracket endpoint. This is not a
finite-difference derivative or a qualitative ε-persistence theorem.
-/

@[expose] public noncomputable section
namespace SingleResidueQuartic.Finite24

open SingleResidueQuartic.Lower
open Table Filter
open scoped Topology Polynomial

theorem analyticAt_table (p : Table) (q : ℂ × ℂ) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => eval toComplex v.2 v.1 p) q := by
  induction p with
  | nil => exact analyticAt_const
  | cons m p ih =>
    have h : AnalyticAt ℂ (fun v : ℂ × ℂ => toComplex m.c*v.2^m.x*v.1^m.y) q :=
      (analyticAt_const.mul (analyticAt_snd.pow _)).mul (analyticAt_fst.pow _)
    convert h.add ih using 1
    funext v
    simp [eval_cons, evalTerm]

/-- Ordinary chain rule for the exact two-variable table and its two formal partials. -/
theorem hasDerivAt_table (p : Table) {f g : ℂ → ℂ} {t f' g' : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun v => eval toComplex (f v) (g v) p)
      (eval toComplex (f t) (g t) (dx p)*f'+
        eval toComplex (f t) (g t) (dy p)*g') t := by
  induction p with
  | nil => simpa [dx,dy] using (hasDerivAt_const t (0:ℂ))
  | cons m p ih =>
    have h := (((hf.pow m.x).const_mul (toComplex m.c)).mul (hg.pow m.y)).add ih
    apply h.congr_deriv
    simp only [dx,dy,List.map_cons,eval_cons,evalTerm,map_mul,map_natCast,Pi.pow_apply]
    ring

/-- Canonical unit-disk root; on the bracket the local window is inside
both this disk and the actual physical disk. -/
def markRoot (u : ℂ) : ℂ := diskRoot (atInput Af u) (atInput Bf u)

def atMark (p : Table) (u : ℂ) : ℂ := eval toComplex (markRoot u) u p

def poleRate (u : ℂ) : ℂ := -atMark (dy Bf) u / atMark (dx Bf) u

def Rf (u : ℂ) : ℂ := atMark Af u / atMark (dx Bf) u

def RfRate (u : ℂ) : ℂ :=
  (atMark (dy Af) u+atMark (dx Af) u*poleRate u-
    Rf u*(atMark (dy (dx Bf)) u+atMark (dx (dx Bf)) u*poleRate u)) /
      atMark (dx Bf) u

theorem markRoot_near {u : ℂ} (hm : DiskMark (atInput Af u) (atInput Bf u) (markRoot u)) :
    AnalyticAt ℂ markRoot u ∧
      ∀ᶠ v in 𝓝 u, DiskMark (atInput Af v) (atInput Bf v) (markRoot v) := by
  have hA : ∀ q : ℂ × ℂ, AnalyticAt ℂ (fun v : ℂ × ℂ => (atInput Af v.1).eval v.2) q :=
    fun q => by simpa only [eval_atInput] using analyticAt_table Af q
  have hB : ∀ q : ℂ × ℂ, AnalyticAt ℂ (fun v : ℂ × ℂ => (atInput Bf v.1).eval v.2) q :=
    fun q => by simpa only [eval_atInput] using analyticAt_table Bf q
  exact diskRoot_analytic_persist hA hB hm

theorem atMark_derivative_ne {u : ℂ}
    (hm : DiskMark (atInput Af u) (atInput Bf u) (markRoot u)) :
    atMark (dx Bf) u ≠ 0 := by
  have hd := hm.simple
  rwa [derivative_atInput,eval_atInput] at hd

theorem markRoot_hasDerivAt {u : ℂ}
    (hm : DiskMark (atInput Af u) (atInput Bf u) (markRoot u)) :
    HasDerivAt markRoot (poleRate u) u := by
  obtain ⟨ha,hnear⟩ := markRoot_near hm
  have hd := ha.differentiableAt.hasDerivAt
  have hev : (fun v => eval toComplex (markRoot v) v Bf) =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [hnear] with v hv
    exact (eval_atInput Bf v (markRoot v)).symm.trans hv.zero
  have h := (hasDerivAt_table Bf hd (hasDerivAt_id u)).congr_of_eventuallyEq hev.symm
  have he := h.unique (hasDerivAt_const u (0:ℂ))
  change atMark (dx Bf) u * deriv markRoot u + atMark (dy Bf) u * 1 = 0 at he
  apply hd.congr_deriv
  unfold poleRate
  apply (eq_div_iff (atMark_derivative_ne hm)).mpr
  linear_combination he

theorem Rf_hasDerivAt {u : ℂ}
    (hm : DiskMark (atInput Af u) (atInput Bf u) (markRoot u)) :
    HasDerivAt Rf (RfRate u) u := by
  have hd := markRoot_hasDerivAt hm
  have hA := hasDerivAt_table Af hd (hasDerivAt_id u)
  have hB := hasDerivAt_table (dx Bf) hd (hasDerivAt_id u)
  have hb := atMark_derivative_ne hm
  have h := hA.div hB hb
  apply h.congr_deriv
  change ((atMark (dx Af) u * poleRate u+atMark (dy Af) u*1) * atMark (dx Bf) u -
    atMark Af u * (atMark (dx (dx Bf)) u * poleRate u+atMark (dy (dx Bf)) u*1)) /
      (atMark (dx Bf) u)^2 = RfRate u
  unfold RfRate Rf
  field_simp
  ring

theorem Rf_real_hasDerivAt {u : ℝ}
    (hm : DiskMark (atInput Af (u:ℂ)) (atInput Bf (u:ℂ)) (markRoot (u:ℂ))) :
    HasDerivAt (fun v : ℝ => (Rf (v:ℂ)).re) (RfRate (u:ℂ)).re u :=
  (Rf_hasDerivAt hm).real_of_complex

end SingleResidueQuartic.Finite24
