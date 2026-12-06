module

public import SingleResidueQuartic.ReturnFlightIntegral
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A closed actual solution segment is extended to all real time.
The real residue operation repeats its image, but is never differentiated
at a seam. At each seam the two one-sided derivatives coincide because
the endpoints and their autonomous vector field values coincide.
This is the first-derivative version of the owner's closed-orbit
periodic gluing argument. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic

open Set Filter Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global periodic solution from a closed solution on one positive
time interval with ordinary derivatives at its endpoints. -/
theorem exists_periodicExtension {V : E → E} {f : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (V (f t)) t) (hclose : f T=f 0) :
    ∃ γ : ℝ → E, Periodic γ T ∧ EqOn γ f (Icc 0 T) ∧
      IsIntegralCurve γ (fun _ => V) ∧ range γ=f '' Icc 0 T := by
  let γ := fun t : ℝ => f (toIcoMod hT 0 t)
  have per : Periodic γ T := fun t => congrArg f (toIcoMod_periodic hT 0 t)
  have hmod (u r : ℝ) : toIcoMod hT 0 u=r ↔ 0≤r ∧ r<T ∧ ∃ k : ℤ, u=r+(k:ℝ)*T := by
    simpa only [mem_Ico,zero_add,zsmul_eq_mul,and_assoc] using
      (toIcoMod_eq_iff (hp:=hT) (a:=0) (b:=u) (c:=r))
  have agree : EqOn γ f (Icc 0 T) := by
    intro t ht
    change f (toIcoMod hT 0 t)=f t
    rcases ht.2.lt_or_eq with h | he
    · rw [(hmod t t).mpr ⟨ht.1,h,0,by simp⟩]
    · rw [he,(hmod T 0).mpr ⟨le_rfl,hT,1,by simp⟩,hclose]
  have h0 : γ 0=f 0 := agree ⟨le_rfl,hT.le⟩
  have hd0 : HasDerivAt γ (V (f 0)) 0 := by
    have hright : γ =ᶠ[𝓝[Ici 0] (0:ℝ)] f := by
      filter_upwards [self_mem_nhdsWithin,
        (gt_mem_nhds hT).filter_mono (nhdsWithin_le_nhds (s:=Ici 0))] with u hu hlt
      exact agree ⟨hu,hlt.le⟩
    have hleft : γ =ᶠ[𝓝[Iic 0] (0:ℝ)] fun u => f (u+T) := by
      filter_upwards [self_mem_nhdsWithin,
        (lt_mem_nhds (neg_lt_zero.mpr hT)).filter_mono (nhdsWithin_le_nhds (s:=Iic 0))] with u hu hlo
      have hm : u+T ∈ Icc 0 T := ⟨by linarith,by linarith [show u≤0 from hu]⟩
      exact (per u).symm.trans (agree hm)
    have hdright : HasDerivWithinAt γ (V (f 0)) (Ici 0) 0 :=
      (hf 0 ⟨le_rfl,hT.le⟩).hasDerivWithinAt.congr_of_eventuallyEq hright h0
    have hdleft' : HasDerivAt (fun u => f (u+T)) (V (f 0)) 0 := by
      have hd : HasDerivAt f (V (f T)) ((fun u : ℝ => u+T) 0) := by
        simpa using hf T ⟨hT.le,le_rfl⟩
      have h := hd.scomp (h:=fun u : ℝ => u+T) (0:ℝ) ((hasDerivAt_id (0:ℝ)).add_const T)
      simpa only [zero_add,one_smul,hclose,id_eq,Function.comp_def] using h
    have hdleft : HasDerivWithinAt γ (V (f 0)) (Iic 0) 0 :=
      hdleft'.hasDerivWithinAt.congr_of_eventuallyEq hleft (by simpa only [zero_add,hclose] using h0)
    have h := hdright.union hdleft
    rw [Set.Ici_union_Iic] at h
    exact hasDerivWithinAt_univ.mp h
  have hd (r : ℝ) (hr : r ∈ Ico 0 T) : HasDerivAt γ (V (γ r)) r := by
    by_cases hzero : r=0
    · subst r
      rwa [h0]
    have hro : r∈Ioo 0 T := ⟨lt_of_le_of_ne hr.1 (Ne.symm hzero),hr.2⟩
    have heq : γ =ᶠ[𝓝 r] f := by
      filter_upwards [isOpen_Ioo.mem_nhds hro] with u hu
      exact agree (Ioo_subset_Icc_self hu)
    rw [agree (Ico_subset_Icc_self hr)]
    exact (hf r (Ico_subset_Icc_self hr)).congr_of_eventuallyEq heq
  refine ⟨γ,per,agree,?_,?_⟩
  · intro t
    let r := toIcoMod hT 0 t
    obtain ⟨hr0,hrT,k,hk⟩ := (hmod t r).mp rfl
    have htr : t-(k:ℝ)*T=r := by linarith
    have h := (hd r ⟨hr0,hrT⟩)
    rw [← htr,per.sub_int_mul_eq k] at h
    have hs := h.scomp t ((hasDerivAt_id t).sub_const ((k:ℝ)*T))
    have heq : (fun u => γ (u-(k:ℝ)*T))=γ := funext fun u => per.sub_int_mul_eq k
    simpa only [Function.comp_def,id_eq,one_smul,heq] using hs
  · rw [← per.image_Icc hT 0,zero_add]
    exact agree.image_eq

end SingleResidueQuartic
