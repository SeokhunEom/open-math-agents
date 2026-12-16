import SigmaOrbitNil

/-! Differentiate the transition through the last nonzero iterate to fix the second derivative of the cofactor. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma ladder (e : b*(D x)^2=a*x^2+z) (h : D a=0) (k : D z=0) (y : D x ≠ 0)
    (f : D (D (D b))=0) (n : ℕ) :
    2*b*D (D (D^[n] x))+(2*n+1)*D b*D (D^[n] x)=
      (2*a-(n:K)^2*D (D b))*D^[n] x := by
  induction n with
  | zero =>
    have l := congrArg D e
    rw [map_add,k,add_zero,sq,sq,D.leibniz,D.leibniz a,D.leibniz x,
      D.leibniz (D x),h] at l
    simp only [smul_eq_mul] at l
    rw [Function.iterate_zero_apply,Nat.cast_zero]
    apply mul_left_cancel₀ y
    linear_combination l
  | succ n ih =>
    have v := congrArg D ih
    have d : D (n:K)=0 := D.map_natCast _
    have m : D (2*(n:K)+1)=0 := by
      rw [map_add,D.leibniz,numeral _ 2,d,D.map_one_eq_zero]
      simp
    have c : D (2*a-(n:K)^2*D (D b))=0 := by
      rw [map_sub,D.leibniz,D.leibniz ((n:K)^2),h,numeral _ 2,f,sq,D.leibniz,d]
      simp
    rw [map_add,D.leibniz _ (D (D (D^[n] x))),D.leibniz _ (D (D^[n] x)),
      D.leibniz _ (D^[n] x),D.leibniz (2:K) b,D.leibniz _ (D b),c,m,numeral _ 2] at v
    simp only [smul_eq_mul] at v
    rw [Nat.cast_succ,Function.iterate_succ_apply']
    linear_combination v

lemma terminal_order (t : Depth D 0 x n w) : D^[n] x=w ∧ D w=0 := by
  have e := t.formula
  rw [show shift D 0 = D.toLinearMap by rw [shift,zero_smul,sub_zero],
    Module.End.pow_apply] at e
  exact ⟨e,by rw [t.base,zero_smul]⟩

lemma curvature (e : b*(D x)^2=a*x^2+z) (h : D a=0) (k : D z=0) (y : D x ≠ 0)
    (f : D (D (D b))=0) (t : Depth D 0 x n w) : (n:K)^2*D (D b)=2*a := by
  have q := ladder e h k y f n
  obtain ⟨r,s⟩ := terminal_order t
  rw [r,s,D.map_zero,mul_zero,mul_zero,add_zero] at q
  exact (sub_eq_zero.mp ((mul_eq_zero.mp q.symm).resolve_right t.nonzero)).symm

#print axioms ladder
#print axioms terminal_order
#print axioms curvature
end
end SigmaOrbit
