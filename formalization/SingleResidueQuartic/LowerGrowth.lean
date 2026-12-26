module

public import SingleResidueQuartic.LowerQuarticCycles
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Ring

/-! An explicit quartic-order consequence of the exact checked count.
A coarse absolute constant suffices for Theorem 1.2; the paper's sharper
limit ratio is not needed for this inequality. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

theorem quarticCount_growth {D : ℕ} (hD : 448≤D) :
    D^4≤(2048*28^4)*quarticCount D := by
  let b := D/14
  let m := b^2
  have hb : 32≤b := by dsimp [b]; omega
  have hm : 1024≤m := pow_le_pow_left' hb 2
  have hd : D≤28*b := by dsimp [b] at *; omega
  have hfirst : m≤4*(m/2-1) := by omega
  have hdiv : ((m/256:ℕ):ℝ)*256≤(m:ℝ) := by exact_mod_cast Nat.div_mul_le_self m 256
  have hπ : 64*Real.pi≤256 := by linarith [Real.pi_lt_four]
  have hfloor : m/256≤⌊(m:ℝ)/(64*Real.pi)⌋₊ := Nat.le_floor
    ((le_div_iff₀ (by positivity : 0<64*Real.pi)).mpr
      ((mul_le_mul_of_nonneg_left hπ (by positivity : 0≤((m/256:ℕ):ℝ))).trans hdiv))
  have hphase : m/256-1≤phasesPerGap m :=
    Nat.sub_le_sub_right hfloor 1
  have hsecond : m≤512*phasesPerGap m :=
    (show m≤512*(m/256-1) by omega).trans (Nat.mul_le_mul_left _ hphase)
  calc
    D^4 ≤ (28*b)^4 := pow_le_pow_left' hd 4
    _ = 28^4*(m*m) := by dsimp [m]; ring
    _ ≤ 28^4*((4*(m/2-1))*(512*phasesPerGap m)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hfirst hsecond)
    _ = (2048*28^4)*quarticCount D := by
      change _ = (2048*28^4)*((m/2-1)*phasesPerGap m)
      ring

theorem quarticCount_pos_of_large {D : ℕ} (hD : 448≤D) : 0<quarticCount D := by
  by_contra! h
  have hz : quarticCount D=0 := Nat.eq_zero_of_le_zero h
  have hh := quarticCount_growth hD
  rw [hz,mul_zero] at hh
  exact (pow_pos (show 0<D by omega) 4).not_ge hh

private theorem real_lower_of_count {D : ℕ} (hD : 448≤D) {C : ℕ∞}
    (hC : (quarticCount D : ℕ∞)≤C) (hfin : C≠⊤) :
    (1/(2048*28^4:ℝ))*(D:ℝ)^4≤(C.toNat:ℝ) := by
  have hNat : quarticCount D≤C.toNat := by
    simpa using ENat.toNat_le_toNat hC hfin
  have hreal : (D:ℝ)^4≤(2048*28^4:ℝ)*(quarticCount D:ℝ) := by
    exact_mod_cast quarticCount_growth hD
  calc
    _ = (D:ℝ)^4/(2048*28^4:ℝ) := by ring
    _ ≤ (quarticCount D:ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    _ ≤ (C.toNat:ℝ) := by exact_mod_cast hNat

/-- The main genuine-class inequalities, for an explicit absolute positive
constant and all D≥448. The upper bounds make C finite, so toNat loses
no value. The exact count and the actual-cycle construction precede this
coarser asymptotic-order consequence. -/
theorem genuine_quartic_growth {D : ℕ} (hD : 448≤D) :
    let F := fun x : {F : ResidueReturnFamily D // F.Genuine} => x.val
    let C := fixedPointSup F
    let Z := zeroOrderSup F
    (1/(2048*28^4:ℝ))*(D:ℝ)^4≤(C.toNat:ℝ) ∧ C≤Z ∧ Z≤((4*D^3*(D+1):ℕ):ℕ∞) := by
  dsimp only
  obtain ⟨hCZ,hZ⟩ := genuine_return_supremum_bounds D
  have hfin := ((hCZ.trans hZ).trans_lt (ENat.natCast_lt_top _)).ne
  exact ⟨real_lower_of_count hD (quarticCount_le_genuine_fixedPointSup (by omega)
      (quarticCount_pos_of_large hD)) hfin,hCZ,hZ⟩

theorem relaxed_quartic_growth {D : ℕ} (hD : 448≤D) :
    let F := (id : ResidueReturnFamily D → ResidueReturnFamily D)
    let C := fixedPointSup F
    let Z := zeroOrderSup F
    (1/(2048*28^4:ℝ))*(D:ℝ)^4≤(C.toNat:ℝ) ∧ C≤Z ∧ Z≤((4*D^3*(D+1):ℕ):ℕ∞) := by
  dsimp only
  obtain ⟨hCZ,hZ⟩ := relaxed_return_supremum_bounds D
  have hfin := ((hCZ.trans hZ).trans_lt (ENat.natCast_lt_top _)).ne
  exact ⟨real_lower_of_count hD (quarticCount_le_relaxed_fixedPointSup (by omega)
      (quarticCount_pos_of_large hD)) hfin,hCZ,hZ⟩

end SingleResidueQuartic.Lower
