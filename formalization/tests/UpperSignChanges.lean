module

import SingleResidueQuartic.UpperSignChanges
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.NormNum

open SingleResidueQuartic MvPolynomial Set Filter
open scoped Topology

noncomputable section

/-! The two sign changes of t²−1 on [-2,0] and [0,2] have opposite
orientations and share an endpoint. Exercise the Proposition 2.1
corollary on actual marked residue data, not a finite sample of zeros. -/

private def H : PlanePolynomial := X 0
private def S : PlanePolynomial := X 1
private def Q : PlanePolynomial := X 0^2-1
private def mark (t : ℝ) : Plane := ((t : ℂ),0)
private def M (t : ℝ) : ℝ := t^2-1
private def a (i : Bool) : ℝ := if i then 0 else -2
private def c (i : Bool) : ℝ := if i then 2 else 0

private theorem coord0 (w : Plane) : planeCoordinates w 0 = w.1 := rfl
private theorem coord1 (w : Plane) : planeCoordinates w 1 = w.2 := rfl

example : Finite Bool ∧ Nat.card Bool ≤ 4 := by
  have hmark (t : ℝ) (_ : t ∈ (univ : Set ℝ)) :
      evalPlane S (mark t) = 0 ∧ evalPlane H (mark t) = (t : ℂ) ∧
        evalPlane (polynomialDenominator S H) (mark t) ≠ 0 := by
    simp [H,S,mark,polynomialDenominator,evalPlane,coord0,coord1]
  have hM : EqOn M (fun t => (1:ℝ) *
      realResidueLevel (normalizedNumerator 1 0 Q H) (polynomialDenominator S H) 0 (mark t))
      (univ : Set ℝ) := by
    intro t _
    simp [M,realResidueLevel,normalizedNumerator,polynomialNumerator,polynomialDenominator,
      H,S,Q,mark,evalPlane,coord0,← Complex.ofReal_pow]
    rw [div_neg,div_one,neg_sub,Complex.sub_re,Complex.ofReal_re,Complex.one_re]
  have han : AnalyticOnNhd ℝ mark (univ : Set ℝ) := fun t _ =>
    (Complex.ofRealCLM.analyticAt t).prod analyticAt_const
  have hab (i : Bool) : a i ≤ c i := by cases i <;> norm_num [a,c]
  have hsub (i : Bool) : Icc (a i) (c i) ⊆ Icc (-2:ℝ) 2 := by
    apply Icc_subset_Icc <;> cases i <;> norm_num [a,c]
  have hdis : Pairwise (fun i j => Disjoint (Ioo (a i) (c i)) (Ioo (a j) (c j))) := by
    intro i j hn
    apply Set.disjoint_left.mpr
    intro t ht ht'
    cases i <;> cases j <;> simp_all [a,c,Set.mem_Ioo] <;> linarith
  have hsign (i : Bool) : M (a i) < 0 ∧ 0 < M (c i) ∨ 0 < M (a i) ∧ M (c i) < 0 := by
    cases i <;> norm_num [a,c,M]
  obtain ⟨hf,hb⟩ := signChanging_subinterval_count_le_residue_degree_product
    (P := 0) (Q := Q) (μ := 1) (c := 0) (u := fun _ => 1)
    (by simp [H,conjugatePolynomial]) isOpen_univ isPreconnected_univ han
    (fun _ _ => analyticAt_const) (by intro t ht; norm_num) hmark hM
    ⟨0,mem_univ _,by norm_num [M]⟩ (subset_univ _) a c hab hsub hdis hsign
  have hQ : Q.totalDegree ≤ 2 :=
    (totalDegree_sub ..).trans (by simp)
  have hr : residueDegreeBudget 0 Q S H ≤ 2 := by
    simpa [residueDegreeBudget,H,S] using hQ
  exact ⟨hf,hb.trans (by simpa [H,S] using Nat.mul_le_mul_left 2 hr)⟩
