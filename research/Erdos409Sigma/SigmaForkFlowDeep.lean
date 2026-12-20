import SigmaForkFlowScore

/-! A positive total weight prevents a generalized eigenvector in the leading cofactor. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeight.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F} {E : Derivation F K K}
variable {i₁ i₂ i₃ i₄ : F} {r₁ y₁ b₁ x₁ : K}

variable [CharZero F]

lemma weight_depth (e : D (b*r^2)=A*(r*y)) (h : D A=0) (u : A≠0)
    (l : Head D o b i₁ b₁) (p : Head D o r i₂ r₁) (s : Head D o y i₃ y₁)
    (i : 0<o i₂+o i₃)
    (f : Depth D i₁ b₁ j w) (g : Depth D i₂ r₁ m a) (k : Depth D i₃ y₁ n z) :
    j+m=n := by
  obtain ⟨q,v,h'⟩ := top e h u l p s i
  have c := (f.mul (g.mul g)).der h'
  have t : Depth D 0 A 0 A :=
    ⟨by simp,by rw [apply_shift,h,zero_smul,sub_zero],u⟩
  have d := t.mul (g.mul k)
  rw [zero_add,zero_add] at d
  rw [q,v] at c
  have := c.same d
  omega

lemma pure (e : D (b*r^2)=A*(r*y)) (h : D A=0) (u : A≠0)
    (e' : D (x*y^2)=B*(y*r)) (h' : D B=0) (u' : B≠0)
    (l : Head D o b i₁ b₁) (p : Head D o r i₂ r₁) (s : Head D o y i₃ y₁)
    (f : Head D o x i₄ x₁) (i : 0<o i₂+o i₃) :
    D b₁=i₁ • b₁ := by
  obtain ⟨j,v,jv⟩ := depth l.member l.ne
  obtain ⟨m,a,ma⟩ := depth p.member p.ne
  obtain ⟨n,w,nw⟩ := depth s.member s.ne
  obtain ⟨k,z,kz⟩ := depth f.member f.ne
  have := weight_depth e h u l p s i jv ma nw
  have := weight_depth e' h' u' f s p (by linarith) kz nw ma
  obtain rfl : j=0 := by omega
  rw [jv.start,jv.base]

#print axioms weight_depth
#print axioms pure
end
end SigmaForkFlow
