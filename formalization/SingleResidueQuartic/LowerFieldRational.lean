module

public import SingleResidueQuartic.LowerShearedField
public import SingleResidueQuartic.LowerRationalLift
public import SingleResidueQuartic.LowerReadout
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Descent of the actual padded field to a single quadratic coefficient
family over ℚ. The extraction is coefficientwise from the checked
Gaussian-rational physical polynomials, not interpolation of the return. -/

@[expose] public noncomputable section

namespace SingleResidueQuartic.Lower

open MvPolynomial

theorem rationalPlane_iff_coeff (P : PlanePolynomial) :
    P ∈ rationalPlanePolynomials ↔ ∀ d, P.coeff d ∈ gaussianRationals := by
  constructor
  · exact rationalPlane_coeff
  · intro h
    classical
    let f : ℂ → gaussianRationals := fun z => if hz : z∈gaussianRationals then ⟨z,hz⟩ else 0
    have hf : f 0=0 := Subtype.ext (by simp [f])
    refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.mapRange f hf P.coeff),?_⟩
    apply (map_mapRange_eq_iff gaussianRationals.subtype f hf P).mpr
    intro d
    simp [f,h d]

theorem rationalPlane_C {z : ℂ} (hz : z ∈ gaussianRationals) :
    C z ∈ rationalPlanePolynomials :=
  ⟨C ⟨z,hz⟩,map_C _ _⟩

theorem rationalPlane_X (i : Fin 2) : X i ∈ rationalPlanePolynomials :=
  ⟨X i,map_X _ _⟩

theorem rationalPlane_pderiv {P : PlanePolynomial} (h : P∈rationalPlanePolynomials) (i : Fin 2) :
    pderiv i P ∈ rationalPlanePolynomials := by
  obtain ⟨Q,rfl⟩ := h
  exact ⟨pderiv i Q,pderiv_map.symm⟩

theorem rationalPlane_conjugate {P : PlanePolynomial} (h : P∈rationalPlanePolynomials) :
    conjugatePolynomial P ∈ rationalPlanePolynomials := by
  rw [rationalPlane_iff_coeff]
  intro d
  have hc := rationalPlane_coeff h d
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := (gaussianRationals_iff _).mp hc
  rw [conjugatePolynomial,coeff_map,starRingEnd_apply,gaussianRationals_iff]
  exact ⟨⟨a,by simpa using ha⟩,⟨-b,by simpa using congrArg Neg.neg hb⟩⟩

theorem gaussianRationals_I : Complex.I∈gaussianRationals := by
  rw [gaussianRationals_iff]
  exact ⟨⟨0,by simp⟩,⟨1,by simp⟩⟩

theorem rationalPhase_rational (q : ℚ) : rationalPhase q∈gaussianRationals :=
  gaussianRationals.add_mem gaussianRationals.one_mem
    (gaussianRationals.mul_mem (SubfieldClass.ratCast_mem _ _) gaussianRationals_I)

theorem rational_baseCoefficient (b : ℕ) {S : PlanePolynomial} (hS : S∈rationalPlanePolynomials) (i : Fin 2) :
    baseCoefficient b S i∈rationalPlanePolynomials := by
  let K := rationalPlanePolynomials
  have hs : shear b∈K := K.sub_mem (rationalPlane_X 1) (K.pow_mem (rationalPlane_X 0) b)
  have hH : shearedEnergy b∈K := K.add_mem (K.pow_mem (rationalPlane_X 0) 2) (K.pow_mem hs 2)
  exact K.mul_mem (K.mul_mem hS (rationalPlane_conjugate hS)) (rationalPlane_pderiv hH i)

theorem rational_perturbCoefficient (b : ℕ) {μ : ℂ} {T S : PlanePolynomial}
    (hμ : μ∈gaussianRationals) (hT : T∈rationalPlanePolynomials) (hS : S∈rationalPlanePolynomials) (i : Fin 2) :
    perturbCoefficient b μ T S i∈rationalPlanePolynomials := by
  let K := rationalPlanePolynomials
  have hs : shear b∈K := K.sub_mem (rationalPlane_X 1) (K.pow_mem (rationalPlane_X 0) b)
  have hZ : shearedCoordinate b∈K := K.add_mem (rationalPlane_X 0)
    (K.mul_mem (rationalPlane_C gaussianRationals_I) hs)
  let F := C μ*T*conjugatePolynomial S*pderiv i (shearedCoordinate b)
  have hF : F∈K :=
    K.mul_mem (K.mul_mem (K.mul_mem (rationalPlane_C hμ) hT) (rationalPlane_conjugate hS))
      (rationalPlane_pderiv hZ i)
  have hc : (1/(2*Complex.I))∈gaussianRationals :=
    gaussianRationals.div_mem gaussianRationals.one_mem
      (gaussianRationals.mul_mem (natCast_mem _ 2) gaussianRationals_I)
  exact K.mul_mem (rationalPlane_C hc) (K.sub_mem hF (rationalPlane_conjugate hF))

theorem realPartPolynomial_rat {P : PlanePolynomial} (hP : P∈rationalPlanePolynomials) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, map (Rat.castHom ℝ) Q=realPartPolynomial P := by
  classical
  let f : ℝ → ℚ := fun x => if hx : ∃ q : ℚ, (q:ℝ)=x then hx.choose else 0
  have hf0 : f 0=0 := by simp [f]
  have h (d : Fin 2 →₀ ℕ) : ∃ q : ℚ, (q:ℝ)=(realPartPolynomial P).coeff d :=
    (gaussianRationals_iff _).mp (rationalPlane_coeff hP d) |>.1
  refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.mapRange f hf0 (realPartPolynomial P).coeff),?_⟩
  apply (map_mapRange_eq_iff (Rat.castHom ℝ) f hf0 (realPartPolynomial P)).mpr
  intro d
  change ((f ((realPartPolynomial P).coeff d) : ℚ) : ℝ) = _
  unfold f
  rw [dite_eq_left (h d)]
  exact (h d).choose_spec

theorem realPartPolynomial_add (P Q : PlanePolynomial) :
    realPartPolynomial (P+Q)=realPartPolynomial P+realPartPolynomial Q := by
  ext d
  simp [Complex.add_re]

theorem realPartPolynomial_sub (P Q : PlanePolynomial) :
    realPartPolynomial (P-Q)=realPartPolynomial P-realPartPolynomial Q := by
  ext d
  simp [Complex.sub_re]

theorem realPartPolynomial_C_mul (e : ℝ) (P : PlanePolynomial) :
    realPartPolynomial (C (e:ℂ)*P)=C e*realPartPolynomial P := by
  ext d
  simp [coeff_C_mul,Complex.mul_re]

theorem realPartPolynomial_complexMap (P : RealPlanePolynomial) :
    realPartPolynomial (map Complex.ofRealHom P)=P := by
  ext d
  simp [coeff_map]

/-- A family represented by three fixed rational coefficient polynomials,
hence a polynomial in the physical variables and ε over ℚ. -/
def RationalQuadraticFamily (F : ℝ → RealPlanePolynomial) : Prop :=
    ∃ P Q R : MvPolynomial (Fin 2) ℚ, ∀ e : ℝ,
      F e=map (Rat.castHom ℝ) P+C e*map (Rat.castHom ℝ) Q+C (e^2)*map (Rat.castHom ℝ) R

theorem physicalField_rational (b D : ℕ) {μ : ℂ} {T S : PlanePolynomial}
    (hμ : μ∈gaussianRationals) (hT : T∈rationalPlanePolynomials) (hS : S∈rationalPlanePolynomials) :
    RationalQuadraticFamily (physicalFieldX b D μ T S) ∧
    RationalQuadraticFamily (physicalFieldY b D μ T S) := by
  obtain ⟨P₀,hP₀⟩ := realPartPolynomial_rat (rational_baseCoefficient b hS 0)
  obtain ⟨P₁,hP₁⟩ := realPartPolynomial_rat (rational_baseCoefficient b hS 1)
  obtain ⟨Q₀,hQ₀⟩ := realPartPolynomial_rat (rational_perturbCoefficient b hμ hT hS 0)
  obtain ⟨Q₁,hQ₁⟩ := realPartPolynomial_rat (rational_perturbCoefficient b hμ hT hS 1)
  constructor
  · refine ⟨-P₁,Q₁,0,fun e => ?_⟩
    unfold physicalFieldX paddedCoefficients unpaddedCoefficient
    simp only [realPartPolynomial_sub,realPartPolynomial_C_mul,← hP₁,← hQ₁,map_neg,map_zero,mul_zero,add_zero]
    ring
  · refine ⟨P₀,-Q₀,X 0^D,fun e => ?_⟩
    unfold physicalFieldY paddedCoefficients unpaddedCoefficient
    rw [realPartPolynomial_add,realPartPolynomial_sub,realPartPolynomial_C_mul,← Complex.ofReal_pow,
      realPartPolynomial_C_mul,← hP₀,← hQ₀]
    have hX : (X 0:PlanePolynomial)^D = map Complex.ofRealHom ((X 0:RealPlanePolynomial)^D) := by simp
    rw [hX,realPartPolynomial_complexMap]
    simp only [map_neg,map_pow,map_X]
    ring

end SingleResidueQuartic.Lower
