module

import SingleResidueQuartic.ReturnBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set SingleResidueQuartic

noncomputable section

-- Both double zeros of the first variation lie at endpoints. At positive
-- ε < 1/4 they split into four distinct fixed points inside the interval.
private def model (p : ℝ × ℝ) : ℝ :=
  (p.2 - p.1) * (p.2 - 2 * p.1) * ((p.2 - 1 + p.1) * (p.2 - 1 + 2 * p.1))

private def ret (p : ℝ × ℝ) : ℝ := p.2 + p.1 * model p

private def M (h : ℝ) : ℝ := h ^ 2 * (h - 1) ^ 2

private theorem model_analytic (p : ℝ × ℝ) : AnalyticAt ℝ model p := by
  have ha : AnalyticAt ℝ (fun q : ℝ × ℝ => 2 * q.1) p :=
    analyticAt_const.fun_mul analyticAt_fst
  have hb : AnalyticAt ℝ (fun q : ℝ × ℝ => q.2 - 1) p :=
    analyticAt_snd.fun_sub analyticAt_const
  exact ((analyticAt_snd.fun_sub analyticAt_fst).fun_mul (analyticAt_snd.fun_sub ha)).fun_mul
    ((hb.fun_add analyticAt_fst).fun_mul (hb.fun_add ha))

private theorem base (h : ℝ) : firstVariation ret h = M h := by
  have hz : model (0, h) = M h := by unfold model M; ring
  have hs : AnalyticAt ℝ (fun e => model (e, h)) 0 :=
    (model_analytic (0, h)).fun_comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hd := (hasDerivAt_id (0 : ℝ)).fun_mul hs.differentiableAt.hasDerivAt
  have hd' : HasDerivAt (fun e => e * model (e, h)) (M h) 0 := by simpa [hz] using hd
  have heq : (fun e => ret (e, h) - h) = (fun e => e * model (e, h)) := by
    funext e
    unfold ret
    ring
  change deriv (fun e => ret (e, h) - h) 0 = M h
  rw [heq, hd'.deriv]

private theorem zeroOrders : zeroOrderCount M (Icc 0 1) = 4 := by
  have han₁ (x : ℝ) : AnalyticAt ℝ (fun h : ℝ => h ^ 2) x := analyticAt_id.pow 2
  have han₂ (x : ℝ) : AnalyticAt ℝ (fun h : ℝ => (h - 1) ^ 2) x :=
    (analyticAt_id.fun_sub analyticAt_const).pow 2
  have hord₀ : analyticOrderAt M 0 = 2 := by
    change analyticOrderAt ((fun h : ℝ => h ^ 2) * (fun h => (h - 1) ^ 2)) 0 = 2
    rw [analyticOrderAt_mul (han₁ 0) (han₂ 0), (han₂ 0).analyticOrderAt_eq_zero.mpr (by norm_num)]
    simpa [Pi.pow_def] using (analyticOrderAt_centeredMonomial (𝕜 := ℝ) (z₀ := 0) (n := 2))
  have hord₁ : analyticOrderAt M 1 = 2 := by
    change analyticOrderAt ((fun h : ℝ => h ^ 2) * (fun h => (h - 1) ^ 2)) 1 = 2
    rw [analyticOrderAt_mul (han₁ 1) (han₂ 1), (han₁ 1).analyticOrderAt_eq_zero.mpr (by norm_num)]
    simpa [Pi.pow_def] using (analyticOrderAt_centeredMonomial (𝕜 := ℝ) (z₀ := 1) (n := 2))
  have hzeros : {h ∈ Icc (0 : ℝ) 1 | M h = 0} = ↑({0, 1} : Finset ℝ) := by
    ext h
    simp only [Set.mem_ofPred_eq, M, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0),
      sub_eq_zero, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact And.right
    · rintro (rfl | rfl) <;> simp
  rw [zeroOrderCount, hzeros, finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet _)]
  simp [analyticOrderNatAt, hord₀, hord₁]

example : ∃ δ : ℝ, 0 < δ ∧ ∀ e ∈ Ioo 0 δ,
    {h ∈ Icc 0 1 | ret (e, h) = h}.Finite ∧ {h ∈ Icc 0 1 | ret (e, h) = h}.ncard ≤ 4 := by
  have hret (h : ℝ) : AnalyticAt ℝ ret (0, h) :=
    analyticAt_snd.fun_add (analyticAt_fst.fun_mul (model_analytic _))
  have hM : AnalyticOnNhd ℝ M univ := by
    intro h _
    unfold M
    fun_prop
  have hne : ∃ h ∈ univ, M h ≠ 0 := ⟨2, mem_univ _, by norm_num [M]⟩
  simpa only [zeroOrders] using exists_small_fixedPoint_count (ret := ret) (M := M)
    (subset_univ (Icc (0 : ℝ) 1)) isOpen_univ isPreconnected_univ hM hne
    (fun h _ => hret h) (by simp [ret]) (fun h _ => base h)

example {e : ℝ} (he : 0 < e) (hes : e < 1 / 4) :
    {h ∈ Icc 0 1 | ret (e, h) = h}.ncard = 4 := by
  have hs : {h ∈ Icc 0 1 | ret (e, h) = h} = ↑({e, 2 * e, 1 - e, 1 - 2 * e} : Finset ℝ) := by
    ext h
    simp only [Set.mem_ofPred_eq, ret, add_eq_left, mul_eq_zero, he.ne', false_or,
      model, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, (h | h) | h | h⟩
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨he.le, by linarith⟩, Or.inl (Or.inl (by ring))⟩
      · exact ⟨⟨by linarith, by linarith⟩, Or.inl (Or.inr (by ring))⟩
      · exact ⟨⟨by linarith, by linarith⟩, Or.inr (Or.inl (by ring))⟩
      · exact ⟨⟨by linarith, by linarith⟩, Or.inr (Or.inr (by ring))⟩
  have h₁ : 1 - e ∉ ({1 - 2 * e} : Finset ℝ) := by simp; linarith
  have h₂ : 2 * e ∉ ({1 - e, 1 - 2 * e} : Finset ℝ) := by simp; constructor <;> linarith
  have h₃ : e ∉ ({2 * e, 1 - e, 1 - 2 * e} : Finset ℝ) := by simp; repeat' (first | constructor | linarith)
  rw [hs, ncard_coe_finset, Finset.card_insert_of_notMem h₃, Finset.card_insert_of_notMem h₂,
    Finset.card_insert_of_notMem h₁, Finset.card_singleton]
