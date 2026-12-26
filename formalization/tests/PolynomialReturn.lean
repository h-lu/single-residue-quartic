module

import SingleResidueQuartic.ReturnBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Set MvPolynomial SingleResidueQuartic
open scoped Topology

noncomputable section

-- The flow rotates at the perturbed speed 1 + ε. The positive x half-axis
-- is a section, and the opposite half-axis is crossed at the intermediate
-- time π for ε = 0. The return germ is constructed, not supplied.
private def P (e : ℝ) : RealPlanePolynomial := (1 + e) • -(X (1 : Fin 2))
private def Q (e : ℝ) : RealPlanePolynomial := (1 + e) • X (0 : Fin 2)
private def H : PlanePolynomial := X (0 : Fin 2) ^ 2 + X (1 : Fin 2) ^ 2
private def launch (h : ℝ) : ℝ × ℝ := (√h, 0)
private def orbit (t : ℝ) : ℝ × ℝ := (Real.cos t, Real.sin t)

private theorem energy_eval (p : ℝ × ℝ) : polynomialEnergy H p = p.1 ^ 2 + p.2 ^ 2 := by
  simp only [polynomialEnergy, H, evalPlane, map_add, map_pow, eval_X]
  change ((((p.1 : ℝ) : ℂ) ^ 2 + ((p.2 : ℝ) : ℂ) ^ 2) : ℂ).re = _
  norm_cast

private theorem v_at_zero (p : ℝ × ℝ) : polynomialField P Q 0 p = (-p.2, p.1) := by
  simp [P, Q, polynomialField, evalRealPlane]

private theorem launch_analytic : AnalyticAt ℝ launch 1 := by
  have ha : AnalyticAt ℝ (fun h : ℝ => Real.exp (Real.log h * (1 / 2))) 1 :=
    ((analyticAt_log (by norm_num : (0 : ℝ) < 1)).fun_mul analyticAt_const).rexp'
  have hs : AnalyticAt ℝ Real.sqrt 1 := ha.congr (Filter.Eventually.mono
    (lt_mem_nhds zero_lt_one) (fun h hh => by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hh]))
  exact hs.prod analyticAt_const

private def ref : ReferenceEnergyOrbit (polynomialField P Q 0) (polynomialEnergy H) (launch 1) 1 where
  period := 2 * Real.pi
  path := orbit
  period_pos := mul_pos (by norm_num) Real.pi_pos
  solves := by
    intro t
    change HasDerivAt orbit (polynomialField P Q 0 (orbit t)) t
    rw [v_at_zero]
    exact (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
  start := by simp [orbit, launch]
  closed := by simp [orbit, launch]
  level := fun t _ => by rw [energy_eval]; exact Real.cos_sq_add_sin_sq t
  no_early_return := by
    intro t ht h
    have hsin : Real.sin t = 0 := congrArg Prod.snd h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    have hpos : (0 : ℝ) < (n : ℝ) := (mul_pos_iff_of_pos_right Real.pi_pos).mp (by simpa only [hn] using ht.1)
    have hlt : (n : ℝ) < 2 := (mul_lt_mul_iff_of_pos_right Real.pi_pos).mp (by simpa only [hn] using ht.2)
    have hpos' : (0 : ℤ) < n := by exact_mod_cast hpos
    have hlt' : n < (2 : ℤ) := by exact_mod_cast hlt
    have hn₁ : n = 1 := by omega
    have htπ : t = Real.pi := by simpa [hn₁] using hn.symm
    have hx := congrArg Prod.fst h
    norm_num [htπ, orbit, launch] at hx
  nonsingular := by simp [v_at_zero, launch]

private def ret : ℝ × ℝ → ℝ := actualEnergyReturn (polynomialField P Q) launch
  (launch '' Ioi 0) (polynomialEnergy H)

example : AnalyticAt ℝ ret (0, 1) ∧ ret (0, 1) = 1 ∧
    ∀ᶠ q in 𝓝 ((0 : ℝ), (1 : ℝ)),
      IsEnergyFirstReturn (polynomialField P Q) launch (launch '' Ioi 0) (polynomialEnergy H) q (ret q) := by
  have hp (e : ℝ) : (P e).totalDegree ≤ 1 := by
    exact (totalDegree_smul_le _ _).trans (by simp)
  have hq (e : ℝ) : (Q e).totalDegree ≤ 1 := by
    exact (totalDegree_smul_le _ _).trans (by simp)
  have hc (R : RealPlanePolynomial) (m : Fin 2 →₀ ℕ) : AnalyticAt ℝ
      (fun e : ℝ => ((1 + e) • R).coeff m) 0 := by
    have he : (fun e : ℝ => ((1 + e) • R).coeff m) = (fun e : ℝ => (1 + e) * R.coeff m) := by
      funext e
      simp
    rw [he]
    exact (analyticAt_const.fun_add analyticAt_id).fun_mul analyticAt_const
  obtain ⟨A⟩ := exists_polynomial_transverseEnergyFlight hp hq
    (hc _) (hc _) isOpen_Ioi (mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)) launch_analytic
    (fun h hh => by simpa [energy_eval, launch] using Real.sq_sqrt hh.le) ref
  obtain ⟨ha, hreturn, hzero⟩ := A.actualReturn_germ (polynomialField_contDiff P Q)
  exact ⟨ha, hzero, hreturn⟩
