module

import SingleResidueQuartic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open SingleResidueQuartic Filter MvPolynomial
open scoped Topology

noncomputable section

private def system : Fin 4 → MvPolynomial (Fin 4) ℂ :=
  ![X 0 * (X 0 - 1), X 0 * X 1, X 0 * X 2, X 0 * X 3]

private def point : Fin 4 → ℂ := ![1, 0, 0, 0]

private theorem point_zero : ∀ i, eval point (system i) = 0 := by
  intro i
  fin_cases i <;> simp [system, point]

private theorem point_isolated :
    ∀ᶠ x in 𝓝 point, (∀ i, eval x (system i) = 0) → x = point := by
  have hne : ∀ᶠ x in 𝓝 point, x 0 ≠ 0 :=
    (continuous_apply (0 : Fin 4)).continuousAt.eventually_ne (by simp [point])
  filter_upwards [hne] with x hx hF
  have h0 : x 0 * (x 0 - 1) = 0 := by simpa [system] using hF 0
  have h1 : x 0 * x 1 = 0 := by simpa [system] using hF 1
  have h2 : x 0 * x 2 = 0 := by simpa [system] using hF 2
  have h3 : x 0 * x 3 = 0 := by simpa [system] using hF 3
  funext i
  fin_cases i
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hx)
  · exact (mul_eq_zero.mp h1).resolve_left hx
  · exact (mul_eq_zero.mp h2).resolve_left hx
  · exact (mul_eq_zero.mp h3).resolve_left hx

/-- The isolated point has a minimal point ideal even though the same four
equations vanish on the entire hyperplane `x₀ = 0`. -/
example :
    PaperLib.AlgebraicGeometry.AffineSpace.IsIsolatedZero ℂ system point ∧
      {x : Fin 4 → ℂ | ∀ i, eval x (system i) = 0}.Infinite := by
  refine ⟨AffineIsolation.isIsolatedZero_of_euclidean point_zero point_isolated, ?_⟩
  let line (t : ℂ) : Fin 4 → ℂ := ![0, t, 0, 0]
  have hinj : Function.Injective line := fun t u h => by
    simpa [line] using congrFun h (1 : Fin 4)
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨t, rfl⟩ i
  fin_cases i <;> simp [line, system]

/-- The count uses the local hypothesis, even in the presence of that hyperplane. -/
example : ({point} : Finset (Fin 4 → ℂ)).card ≤ ∏ _ : Fin 4, (2 : ℕ) := by
  classical
  apply AffineIsolation.card_le_prod_totalDegree_of_euclidean system
  · intro i
    have hmul (G : MvPolynomial (Fin 4) ℂ) (hG : G.totalDegree ≤ 1) :
        (X 0 * G).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (by simpa using Nat.add_le_add_left hG 1)
    have hsub : (X (0 : Fin 4) - 1 : MvPolynomial (Fin 4) ℂ).totalDegree ≤ 1 := by
      simpa using totalDegree_sub_C_le (X 0 : MvPolynomial (Fin 4) ℂ) 1
    fin_cases i
    · simpa [system] using hmul (X 0 - 1) hsub
    · simpa [system] using hmul (X 1) (by simp)
    · simpa [system] using hmul (X 2) (by simp)
    · simpa [system] using hmul (X 3) (by simp)
  · intro a ha
    rw [Finset.mem_singleton] at ha
    subst a
    exact ⟨point_zero, point_isolated⟩

/-- In a square four-variable system an identically zero equation contributes
degree zero. The local-isolation hypothesis then forces the collection to be empty. -/
example (F : Fin 4 → MvPolynomial (Fin 4) ℂ) (hF : F 0 = 0)
    (T : Finset (Fin 4 → ℂ)) (hT : ∀ a ∈ T, (∀ i, eval a (F i) = 0) ∧
      ∀ᶠ x in 𝓝 a, (∀ i, eval x (F i) = 0) → x = a) :
    T = ∅ := by
  have hcard := AffineIsolation.card_le_prod_totalDegree_of_euclidean F
    (fun i => (F i).totalDegree) (fun _ => le_rfl) T hT
  have hprod : (∏ i, (F i).totalDegree) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [hF])
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hprod ▸ hcard))
