import SigmaOrbitLeading

/-! The scalar in the top component of the cofactor is the inverse square of the leading weight. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]

lemma scale (a₀ : D a=0) (w₀ : D w=0) (e : w*(D v)^2=a*v^2)
    (i : v ∈ part D p) (j : v≠0) (t : p≠0) :
    w = (p^2)⁻¹ • a := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨n,b,h⟩ := depth i j
  have u : shift D 0 w=0 := by rw [apply_shift,w₀,zero_smul,sub_zero]
  have r : shift D 0 a=0 := by rw [apply_shift,a₀,zero_smul,sub_zero]
  have c := h.der t
  have f := shift_eigen u (p+p) (D v*D v) (n+n)
  have g := shift_eigen r (p+p) (v*v) (n+n)
  rw [sq,sq] at e
  rw [e,g,c.lead c,h.lead h] at f
  have m : ((n+n).choose n:K)≠0 := by exact_mod_cast
    (Nat.choose_pos (show n ≤ n+n by omega)).ne'
  have d : a=w*(algebraMap F K p)^2 := by
    simp only [Algebra.smul_def] at f
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero m h.nonzero) h.nonzero)
    linear_combination f
  rw [Algebra.smul_def,map_inv₀,map_pow,d]
  have z : algebraMap F K p≠0 := (map_ne_zero_iff _ (algebraMap F K).injective).mpr t
  field_simp

#print axioms scale
end
end SigmaOrbit
