import SigmaOrbitSimple

/-! The constant term 3A − 4 has a simple zero in every grading moving A by nonzero weight. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
variable {E : Derivation F K K} {c : K}

lemma level (e : D a=p • a) (u : a≠0) (i : p≠0) :
    ∃ P : K → Prop,Place D P ∧ Vanishes D P (3*a-4) 1 := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have t : D (3*a)=p • (3*a) := by
    rw [D.leibniz,numeral _ 3,e,smul_zero,add_zero,smul_eq_mul,Algebra.smul_def,
      Algebra.smul_def]
    ring
  have b : 3*a≠0 := mul_ne_zero (by norm_num) u
  have z : D (-4)=0 := by rw [map_neg,numeral _ 4,neg_zero]
  have s := Submodule.add_mem (pool D) (eigen_mem t) (fixed z)
  obtain ⟨P,k,f⟩ := place s (fun y v => translated t b i z (by norm_num) v)
  refine ⟨P,k,?_,?_⟩
  · intro j l
    have : j=0 := by omega
    subst j
    rw [Function.iterate_zero_apply,sub_eq_add_neg]
    exact f
  rw [Function.iterate_one,map_sub,t,numeral _ 4,sub_zero]
  intro j
  exact k.unit t b (by simpa only [inv_smul_smul₀ i] using k.smul p⁻¹ j)

omit [CharZero F] in
lemma eigen_sub (e : D a=p • a) (k : D c=p • c) :
    D (2*a-c)=p • (2*a-c) := by
  rw [map_sub,D.leibniz,numeral _ 2,e,k,smul_zero,add_zero,smul_eq_mul,
    Algebra.smul_def,Algebra.smul_def,Algebra.smul_def]
  ring

#print axioms level
#print axioms eigen_sub
end
end SigmaOrbit
