module

public import SingleResidueQuartic.Finite24FieldTable
public import SingleResidueQuartic.Finite24Root
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Additional exact checks of the frozen bandwidth and top padding. -/

@[expose] public noncomputable section
namespace SingleResidueQuartic.Finite24

open SingleResidueQuartic.Lower
open Table
open scoped Polynomial

theorem clearLift_unit {p : Table} (hp : FlatCap (flatTable (traceLift p)) 6)
    (hd : (asPoly p).natDegree≤12) :
    atInput (clearLift p) 1 = asPoly p := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ))).mono
  intro z hz
  have hz0 : z≠0 := by simpa using hz
  change (atInput (clearLift p) 1).eval z=(asPoly p).eval z
  rw [eval_atInput,eval_clearLift p hp 1 hz0]
  let q := point 1 z
  have h := point_coordinates 1 hz0
  have he : q.1^2+(q.2-q.1^2)^2=1 := by
    rw [← eval_energy 2 q.1 q.2]
    exact h.1
  have hc : q.1+Complex.I*(q.2-q.1^2)=z := by
    rw [← eval_coordinate 2 q.1 q.2]
    exact h.2
  have ht := eval_shiftedLift (b:=2) (m:=6) (by decide) hd he
  rw [hc] at ht
  exact ht

private theorem unit_degrees :
    (asPoly B0).natDegree ≤ 12 ∧ (asPoly B1).natDegree ≤ 12 ∧
      (asPoly A0).natDegree ≤ 12 ∧ (asPoly A1).natDegree ≤ 12 := by
  have hB0 : asPoly B0 = circleDenominator 2 R 0 := by simpa using (B_input 0).symm
  have hB1 : asPoly B1 = circleDenominator 2 R 1-circleDenominator 2 R 0 := by
    rw [B_input 1, B_input 0]
    simp
  have hA0 : asPoly A0 = circleNumerator 2 9 R 0 := by simpa using (A_input 0).symm
  have hA1 : asPoly A1 = circleNumerator 2 9 R 1-circleNumerator 2 9 R 0 := by
    rw [A_input 1,A_input 0]
    simp
  rw [hB0,hB1,hA0,hA1]
  refine ⟨(circleDenominator_natDegree_le ..).trans (by decide),?_,
    (circleNumerator_natDegree_le ..).trans (by decide),?_⟩
  · exact Polynomial.natDegree_sub_le_of_le
      ((circleDenominator_natDegree_le 2 R (1:ℂ)).trans (by decide : 2*2≤12))
      ((circleDenominator_natDegree_le 2 R (0:ℂ)).trans (by decide : 2*2≤12))
  · exact Polynomial.natDegree_sub_le_of_le (circleNumerator_natDegree_le ..)
      (circleNumerator_natDegree_le ..)

theorem exact_unit_traces :
    atInput (clearLift B0) 1 = asPoly B0 ∧ atInput (clearLift B1) 1 = asPoly B1 ∧
      atInput (clearLift A0) 1 = asPoly A0 ∧ atInput (clearLift A1) 1 = asPoly A1 :=
  ⟨clearLift_unit B0_flatCap unit_degrees.1,clearLift_unit B1_flatCap unit_degrees.2.1,
    clearLift_unit A0_flatCap unit_degrees.2.2.1,clearLift_unit A1_flatCap unit_degrees.2.2.2⟩

/-- All actual nonzero monomials in the cleared table obey the indicated
Z-degree cap, before fixing its second variable u. -/
def ZCap (p : Table) (n : ℕ) : Prop := ∀ m ∈ p, m.c=0 ∨ m.x≤n

private theorem zCap_of_all {p : Table} {n : ℕ}
    (h : p.all (fun m => decide (m.c=0 ∨ m.x≤n))=true) : ZCap p n := by
  intro m hm
  exact of_decide_eq_true (List.all_eq_true.mp h m hm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem Bf_ZCap : ZCap Bf 10 := by
  apply zCap_of_all
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem Af_ZCap : ZCap Af 12 := by
  apply zCap_of_all
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem Bf_Z10_coeff_nonzero : Bf.coeff 10 0≠0 := by
  decide +kernel

theorem atInput_degree_le (p : Table) {n : ℕ} (h : ZCap p n) (u : ℂ) :
    (atInput p u).natDegree≤n := by
  induction p with
  | nil => simp [atInput]
  | cons m p ih =>
    have hhead := h m (by simp)
    have htail : ZCap p n := fun a ha => h a (by simp [ha])
    change (evalTerm (Polynomial.C.comp toComplex) Polynomial.X (Polynomial.C u) m+
      atInput p u).natDegree≤n
    apply Polynomial.natDegree_add_le_of_degree_le _ (ih htail)
    rcases hhead with h0|h0
    · simp [evalTerm,h0]
    · unfold evalTerm
      simp only [RingHom.comp_apply, ← Polynomial.C_pow]
      have hc : (Polynomial.C (u^m.y)).natDegree≤0 := by simp
      exact (Polynomial.natDegree_mul_le_of_le
        ((Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_X_pow_le _))
        hc).trans (by omega)

theorem Bf_degree_le (u : ℂ) : (atInput Bf u).natDegree≤10 :=
  atInput_degree_le Bf Bf_ZCap u
theorem Af_degree_le (u : ℂ) : (atInput Af u).natDegree≤12 :=
  atInput_degree_le Af Af_ZCap u

/-- The top physical coefficient is literally ε², so the degree-24
padding has not merely supplied a formal upper-degree bound. -/
theorem fieldY_top_coefficient : fieldY.coeff (exponent 24 0) = (epsilonQ:ℝ)^2 := by
  have hz : (unpaddedCoefficient 2 1 (epsilonQ:ℂ) T S 0).coeff (exponent 24 0)=0 := by
    by_contra hn
    have h := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two,exponent_X,exponent_Y] at h
    have hcap := unpadded_degree_le (epsilonQ:ℂ) 0
    omega
  unfold fieldY physicalFieldY
  rw [coeff_realPartPolynomial,Complex.ofReal_ratCast]
  change ((unpaddedCoefficient 2 1 (epsilonQ:ℂ) T S 0+
    MvPolynomial.C ((epsilonQ:ℂ)^2)*MvPolynomial.X 0^24).coeff (exponent 24 0)).re=_
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hz,zero_add,
    MvPolynomial.C_mul_X_pow_eq_monomial]
  have he : (Finsupp.single (0:Fin 2) 24)=exponent 24 0 := by simp [exponent]
  rw [he,MvPolynomial.coeff_monomial,ite_eq_left rfl,← Complex.ofReal_ratCast,← Complex.ofReal_pow,
    Complex.ofReal_re]

end SingleResidueQuartic.Finite24
