import SigmaOrbitLevel

/-! A cofactor axis of weight p cannot act on a coordinate of nilpotent degree at least two. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
variable {E : Derivation F K K} {c : K}

theorem at_vertex {d : ℕ} (e : b*(D x)^2=a*x^2+(3*a-4)) (h : D a=0) (y : D x≠0)
    (u : a≠0) (f : D (D (D b))=0) (s : D^[d+1] x=0) (w : (d:K)^2*D (D b)=2*a)
    (r₂ : 1 < d) (g : E a=p • a) (l : E (D (D b))=p • D (D b)) (np : p≠0)
    (i : x∈pool E) (j : b∈pool E) (m : ∀ z∈pool E,D z∈pool E)
    {v : K} (t : value D v (D b)=0) (z : v∈pool E) : False := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have k : D (3*a-4)=0 := by
    rw [map_sub,D.leibniz,numeral _ 3,numeral _ 4,h]
    simp
  let G (q : ℕ) := value D v (D^[q] x)
  have r (q : ℕ) : G q∈pool E := eval_pool m (iter_pool m i _) z (stop_at s _)
  have j' : value D v b∈pool E := eval_pool m j z (show D^[3] b=0 from f)
  have b' : G (d+1)=0 := by
    rw [show G (d+1)=value D v (D^[d+1] x) from rfl,s,eval_fixed v D.map_zero]
  have t' : G 0=0 ∨ G 1=0 := parity w u (eval_ladder e h k y f t s) b'
  have nn : 2*a-D (D b)≠0 := by simpa using active w u r₂
  obtain ⟨P,L,f'⟩ := level g u np
  have z' : 2*G 3∈pool E := product_mem (fixed (numeral E 2)) (r 3)
  have q₁ : value D v b*(2*G 3)=(2*a-D (D b))*G 1 := by
    have p₁ := eval_ladder e h k y f t s 1
    rw [Nat.cast_one,one_pow,one_mul] at p₁
    rw [←mul_assoc,mul_comm (value D v b)]
    exact p₁
  exact vertex L (r 0) (r 1) j' g u f' (eval_edge e h k f s v) t' (eigen_sub g l) nn z' q₁

#print axioms at_vertex
end
end SigmaOrbit
