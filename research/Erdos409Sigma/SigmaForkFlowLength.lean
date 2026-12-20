import SigmaCrossGrowthTight

/-! Degrees in a nilpotent flow with two square factors. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable [CharZero F]

omit [CharZero F] in
lemma positive_degree (h : Depth D 0 x n z) (nz : D x≠0) : 0<n := by
  by_contra! h0
  obtain rfl : n=0 := by omega
  exact nz (by rw [h.start,h.base,zero_smul])

lemma degree (l : Depth D 0 b i w) (p : Depth D 0 r m f) (s : Depth D 0 y n g)
    (nb : D b≠0) (e : D (b*r^2)=A*(r*y)) (h : D A=0) (u : A≠0) :
    i+(m+m)=m+n+1 := by
  have v := positive_degree l nb
  have l' := l.mul (p.mul p)
  rw [zero_add,zero_add,←sq] at l'
  have t : Depth D 0 A 0 A :=
    ⟨by simp,by rw [apply_shift,h,zero_smul,sub_zero],u⟩
  have k := t.mul (p.mul s)
  rw [zero_add,zero_add,zero_add] at k
  obtain ⟨j,d⟩ := Nat.exists_eq_succ_of_ne_zero (show i+(m+m)≠0 by omega)
  rw [d] at l'
  have r' := l'.zero_step
  rw [e] at r'
  have := r'.same k
  omega

lemma lengths (l : Depth D 0 b i w) (k : Depth D 0 x j z)
    (p : Depth D 0 r m f) (s : Depth D 0 y n g)
    (nb : D b≠0) (nx : D x≠0)
    (e : D (b*r^2)=A*(r*y)) (h : D A=0) (u : A≠0)
    (e' : D (x*y^2)=B*(y*r)) (h' : D B=0) (u' : B≠0) :
    m=n ∧ D (D b)=0 ∧ D (D x)=0 := by
  have := degree l p s nb e h u
  have := degree k s p nx e' h' u'
  have := positive_degree l nb
  have := positive_degree k nx
  obtain rfl : i=1 := by omega
  obtain rfl : j=1 := by omega
  refine ⟨by omega,?_,?_⟩
  · rw [l.zero_step.start,l.base,zero_smul]
  · rw [k.zero_step.start,k.base,zero_smul]

#print axioms positive_degree
#print axioms degree
#print axioms lengths
end
end SigmaForkFlow
