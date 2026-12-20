import SigmaForkFlowNilpotent

/-! Choose a cyclotomic root over the constants for a normalized shift. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeight.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F} {E : Derivation F K K}

lemma third_root (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] : ∃ z : F,z^2+z+1=0 := by
  obtain ⟨z,h⟩ := IsAlgClosed.exists_pow_nat_eq (-3:F) (show 0<(2:ℕ) by decide)
  exact ⟨(z-1)/2,by linear_combination h/4⟩

lemma shift_parameter [CharZero F] [IsAlgClosed F]
    (i : D q=0) (j : E q=1) (h : s≠0) :
    ∃ z t : K,z^2+z+1=0 ∧ D t=0 ∧ E (E (s • q))=0 ∧ s • q+t*E (s • q)=z := by
  obtain ⟨z,l⟩ := third_root F
  refine ⟨algebraMap F K z,algebraMap F K (z/s)-q,?_,?_,?_,?_⟩
  · simpa using congrArg (algebraMap F K) l
  · rw [map_sub,Derivation.map_algebraMap,i,sub_zero]
  · rw [Derivation.map_smul,j,Derivation.map_smul,E.map_one_eq_zero,smul_zero]
  · have n := (map_ne_zero_iff _ (algebraMap F K).injective).mpr h
    rw [Derivation.map_smul,j,Algebra.smul_def,Algebra.smul_def,map_div₀]
    field_simp
    ring

#print axioms third_root
#print axioms shift_parameter
end
end SigmaForkFlow
