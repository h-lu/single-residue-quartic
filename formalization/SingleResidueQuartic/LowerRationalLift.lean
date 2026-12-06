module

public import SingleResidueQuartic.LowerMovingOval
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Coefficient field of the concrete lift

The rational poles, rational circle radius and rational choice of η give
physical polynomials over ℚ(i). This check is independent of any
choice or approximation made for the continued marked roots.
-/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open Polynomial

/-- The complexification of a real subfield, as in the owner's
Waterdrop.CoefficientFields. -/
def complexify (K : Subfield ℝ) : Subfield ℂ where
  carrier := {z | z.re ∈ K ∧ z.im ∈ K}
  zero_mem' := ⟨K.zero_mem,K.zero_mem⟩
  one_mem' := ⟨K.one_mem,K.zero_mem⟩
  add_mem' := fun ha hb => ⟨K.add_mem ha.1 hb.1,K.add_mem ha.2 hb.2⟩
  neg_mem' := fun ha => ⟨K.neg_mem ha.1,K.neg_mem ha.2⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨by rw [Complex.mul_re]; exact K.sub_mem (K.mul_mem ha.1 hb.1) (K.mul_mem ha.2 hb.2),
      by rw [Complex.mul_im]; exact K.add_mem (K.mul_mem ha.1 hb.2) (K.mul_mem ha.2 hb.1)⟩
  inv_mem' := by
    intro z hz
    have hnorm : Complex.normSq z ∈ K :=
      K.add_mem (K.mul_mem hz.1 hz.1) (K.mul_mem hz.2 hz.2)
    exact ⟨by rw [Complex.inv_re]; exact K.div_mem hz.1 hnorm,
      by rw [Complex.inv_im]; exact K.div_mem (K.neg_mem hz.2) hnorm⟩

abbrev gaussianRationals : Subfield ℂ := complexify (Rat.castHom ℝ).fieldRange

theorem gaussianRationals_iff (z : ℂ) :
    z ∈ gaussianRationals ↔ (∃ a : ℚ, (a:ℝ)=z.re) ∧ (∃ a : ℚ, (a:ℝ)=z.im) := Iff.rfl

private theorem I_mem : Complex.I ∈ gaussianRationals := by
  change Complex.I.re ∈ (Rat.castHom ℝ).fieldRange ∧ Complex.I.im ∈ (Rat.castHom ℝ).fieldRange
  simp

abbrev rationalCirclePolynomials : Subring (ℂ[X]) := liftsRing gaussianRationals.subtype

/-- A physical polynomial in the image of the Gaussian-rational coefficient ring. -/
abbrev rationalPlanePolynomials : Subring PlanePolynomial :=
  (MvPolynomial.map (σ := Fin 2) gaussianRationals.subtype).range

private theorem circle_coeff_mem {p : ℂ[X]} (hp : p ∈ rationalCirclePolynomials) (j : ℕ) :
    p.coeff j ∈ gaussianRationals := by
  obtain ⟨q,rfl⟩ := (mem_lifts _).mp ((lifts_iff_liftsRing _ _).mpr hp)
  rw [coeff_map]
  exact (q.coeff j).property

private theorem circle_mem_C {c : ℂ} (hc : c ∈ gaussianRationals) :
    C c ∈ rationalCirclePolynomials :=
  (lifts_iff_liftsRing _ _).mp (C_mem_lifts gaussianRationals.subtype ⟨c,hc⟩)

private theorem circle_mem_X : (X : ℂ[X]) ∈ rationalCirclePolynomials :=
  (lifts_iff_liftsRing _ _).mp (X_mem_lifts gaussianRationals.subtype)

private theorem circle_mem_comp {p q : ℂ[X]} (hp : p ∈ rationalCirclePolynomials)
    (hq : q ∈ rationalCirclePolynomials) : p.comp q ∈ rationalCirclePolynomials := by
  obtain ⟨p,rfl⟩ := (mem_lifts _).mp ((lifts_iff_liftsRing _ _).mpr hp)
  obtain ⟨q,rfl⟩ := (mem_lifts _).mp ((lifts_iff_liftsRing _ _).mpr hq)
  exact (lifts_iff_liftsRing _ _).mp ((mem_lifts _).mpr ⟨p.comp q,map_comp _ _ _⟩)

private theorem circle_mem_derivative {p : ℂ[X]} (hp : p ∈ rationalCirclePolynomials) :
    p.derivative ∈ rationalCirclePolynomials := by
  obtain ⟨q,rfl⟩ := (mem_lifts _).mp ((lifts_iff_liftsRing _ _).mpr hp)
  exact (lifts_iff_liftsRing _ _).mp ((mem_lifts _).mpr ⟨q.derivative,by rw [derivative_map]⟩)

private theorem circle_mem_rat (p : ℚ[X]) : p.map (Rat.castHom ℂ) ∈ rationalCirclePolynomials := by
  apply (lifts_iff_liftsRing _ _).mp
  rw [lifts_iff_coeff_lifts]
  intro j
  rw [coeff_map]
  exact ⟨⟨↑(p.coeff j),SubfieldClass.ratCast_mem gaussianRationals _⟩,rfl⟩

theorem frozen_circle_rational (n N : ℕ) (R : ℚ) {t : ℂ} (ht : t ∈ gaussianRationals) :
    circleNumerator n N R t ∈ rationalCirclePolynomials ∧
      circleDenominator n R t ∈ rationalCirclePolynomials := by
  let K := rationalCirclePolynomials
  have hp : pencil n t ∈ K :=
    K.sub_mem (K.neg_mem (circle_mem_rat _)) (K.mul_mem (circle_mem_C ht) (circle_mem_rat _))
  have hW : circleCoordinate R ∈ K :=
    K.add_mem (circle_mem_C (gaussianRationals.mul_mem ((natCast_mem gaussianRationals 2)) I_mem))
      (K.mul_mem (circle_mem_C (SubfieldClass.ratCast_mem gaussianRationals R)) circle_mem_X)
  exact ⟨K.mul_mem (K.mul_mem (circle_mem_C (SubfieldClass.ratCast_mem gaussianRationals R))
    (K.pow_mem hW N)) (circle_mem_comp (circle_mem_derivative hp) hW),circle_mem_comp hp hW⟩

private theorem plane_mem_C {c : ℂ} (hc : c ∈ gaussianRationals) :
    MvPolynomial.C c ∈ rationalPlanePolynomials :=
  ⟨MvPolynomial.C ⟨c,hc⟩,MvPolynomial.map_C _ _⟩

private theorem plane_mem_X (i : Fin 2) :
    MvPolynomial.X i ∈ rationalPlanePolynomials := ⟨MvPolynomial.X i,MvPolynomial.map_X _ _⟩

theorem rationalPlane_coeff {p : PlanePolynomial} (hp : p ∈ rationalPlanePolynomials)
    (d : Fin 2 →₀ ℕ) : p.coeff d ∈ gaussianRationals := by
  obtain ⟨q,rfl⟩ := hp
  rw [MvPolynomial.coeff_map]
  exact (q.coeff d).property

theorem liftPower_rational (b j : ℕ) : liftPower b j ∈ rationalPlanePolynomials := by
  let K := rationalPlanePolynomials
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [liftPower_eq]
    split_ifs
    · exact K.add_mem (K.sub_mem (K.sub_mem
        (K.mul_mem (K.mul_mem (plane_mem_C ((natCast_mem gaussianRationals 2))) (plane_mem_X 1)) (ih _ (by omega)))
        (K.mul_mem (K.pow_mem (plane_mem_X 1) 2) (ih _ (by omega)))) (ih _ (by omega))) (ih _ (by omega))
    · exact K.pow_mem (plane_mem_X 0) j

theorem liftHorizontal_rational (b k : ℕ) {p : ℂ[X]} (hp : p ∈ rationalCirclePolynomials) :
    liftHorizontal b k p ∈ rationalPlanePolynomials := by
  unfold liftHorizontal
  exact rationalPlanePolynomials.sum_mem (fun j _ =>
    rationalPlanePolynomials.mul_mem (plane_mem_C (circle_coeff_mem hp j)) (liftPower_rational b j))

private theorem splitPower_rational {c : ℂ} (hc : c ∈ gaussianRationals) (k : ℕ) :
    (splitPower c k).1 ∈ rationalCirclePolynomials ∧ (splitPower c k).2 ∈ rationalCirclePolynomials := by
  let K := rationalCirclePolynomials
  induction k with
  | zero => exact ⟨K.one_mem,K.zero_mem⟩
  | succ k ih =>
    exact ⟨K.add_mem (K.mul_mem circle_mem_X ih.1)
      (K.mul_mem (K.mul_mem (circle_mem_C hc) (K.sub_mem K.one_mem (K.pow_mem circle_mem_X 2))) ih.2),
      K.add_mem (K.mul_mem circle_mem_X ih.2) (K.mul_mem (circle_mem_C hc) ih.1)⟩

private theorem shear_rational (b : ℕ) : shear b ∈ rationalPlanePolynomials :=
  rationalPlanePolynomials.sub_mem (plane_mem_X 1) (rationalPlanePolynomials.pow_mem (plane_mem_X 0) b)

private theorem liftCirclePower_rational (b : ℕ) {c : ℂ} (hc : c ∈ gaussianRationals) (k : ℕ) :
    liftCirclePower b c k ∈ rationalPlanePolynomials := by
  let K := rationalPlanePolynomials
  unfold liftCirclePower
  split_ifs
  · exact K.one_mem
  · exact K.add_mem (liftHorizontal_rational b k (splitPower_rational hc k).1)
      (K.mul_mem (shear_rational b) (liftHorizontal_rational b (k-1) (splitPower_rational hc k).2))

theorem shiftedLift_rational (b m : ℕ) {p : ℂ[X]} (hp : p ∈ rationalCirclePolynomials) :
    shiftedLift b m p ∈ rationalPlanePolynomials := by
  unfold shiftedLift
  apply rationalPlanePolynomials.sum_mem
  intro j _
  apply rationalPlanePolynomials.mul_mem (plane_mem_C (circle_coeff_mem hp j))
  unfold shiftedBasis
  split_ifs
  · exact liftCirclePower_rational b I_mem _
  · exact liftCirclePower_rational b (gaussianRationals.neg_mem I_mem) _

theorem liftedAffine_rational (b m : ℕ) {η : ℂ} (he : η ∈ gaussianRationals)
    {p₀ p₁ : ℂ[X]} (h₀ : p₀ ∈ rationalCirclePolynomials) (h₁ : p₁ ∈ rationalCirclePolynomials) :
    liftedAffine b m η p₀ p₁ ∈ rationalPlanePolynomials := by
  let K := rationalPlanePolynomials
  have hH : shearedEnergy b ∈ K :=
    K.add_mem (K.pow_mem (plane_mem_X 0) 2) (K.pow_mem (shear_rational b) 2)
  exact K.add_mem (shiftedLift_rational b m h₀) (K.mul_mem
    (K.mul_mem (plane_mem_C (gaussianRationals.inv_mem he)) (K.sub_mem hH K.one_mem))
    (shiftedLift_rational b m h₁))

private theorem AffineTrace.rational_coefficients {m : ℕ} (A : AffineTrace m)
    (h₀ : A.input 0 ∈ rationalCirclePolynomials) (h₁ : A.input 1 ∈ rationalCirclePolynomials) :
    A.constant ∈ rationalCirclePolynomials ∧ A.slope ∈ rationalCirclePolynomials := by
  refine ⟨?_,?_⟩
  · simpa [AffineTrace.input] using h₀
  · have h := rationalCirclePolynomials.sub_mem h₁ h₀
    simpa [AffineTrace.input] using h

/-- Each rational η gives exact Gaussian-rational physical coefficients
for the same frozen pair, not new inputs at the moved zeros. -/
theorem OvalLift.frozen_rational {b m n N : ℕ} (L : OvalLift b m) (R : ℚ)
    (h : ∀ t : ℂ, L.A.input t = circleNumerator n N R t ∧ L.B.input t = circleDenominator n R t)
    (η : ℚ) :
    L.T (η : ℝ) ∈ rationalPlanePolynomials ∧ L.S (η : ℝ) ∈ rationalPlanePolynomials := by
  obtain ⟨ha₀,ha₁⟩ := L.A.rational_coefficients
    (by rw [(h 0).1]; exact (frozen_circle_rational n N R gaussianRationals.zero_mem).1)
    (by rw [(h 1).1]; exact (frozen_circle_rational n N R gaussianRationals.one_mem).1)
  obtain ⟨hb₀,hb₁⟩ := L.B.rational_coefficients
    (by rw [(h 0).2]; exact (frozen_circle_rational n N R gaussianRationals.zero_mem).2)
    (by rw [(h 1).2]; exact (frozen_circle_rational n N R gaussianRationals.one_mem).2)
  have he : ((η : ℝ) : ℂ) ∈ gaussianRationals := by
    rw [Complex.ofReal_ratCast]
    exact SubfieldClass.ratCast_mem gaussianRationals η
  exact ⟨liftedAffine_rational b m he ha₀ ha₁,liftedAffine_rational b m he hb₀ hb₁⟩

end SingleResidueQuartic.Lower
