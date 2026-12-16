import SigmaOrbitObstruction

/-! A positive leading weight forces the top part of the cofactor to have weight zero and to be constant along the derivation. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]

lemma leading (a₀ : D a=0) (a₁ : a≠0) (z₀ : D z=0)
    (e : b*D x^2=a*x^2+z) (f : Head D o x p v) (k : Head D o b q w)
    (u : 0 < o p) :
    q=0 ∧ D w=0 ∧ w*(D v)^2=a*v^2 := by
  have np : p≠0 := fun d => by rw [d,map_zero] at u; exact lt_irrefl _ u
  have g := f.der np
  have r := k.mul (g.mul g)
  have t := (constant o a₀ a₁).mul (f.mul f)
  rw [zero_add] at t
  have c : z∈lower D o (o (p+p)) := by
    by_cases n : z=0
    · rw [n]; exact Submodule.zero_mem _
    exact lower_mem (constant o z₀ n).member (by rw [map_zero,map_add]; linarith)
  have t' : Head D o (a*(x*x)+z) (p+p) (a*(v*v)) := by
    refine ⟨t.member,t.ne,?_⟩
    rw [add_sub_right_comm]
    exact Submodule.add_mem _ t.rest c
  rw [sq,sq] at e
  rw [e] at r
  obtain ⟨s,h⟩ := r.same t'
  have l : q=0 := add_right_cancel (s.trans (zero_add _).symm)
  subst q
  obtain ⟨n,d,i⟩ := depth f.member f.ne
  obtain ⟨m,y,j⟩ := depth k.member k.ne
  have jd := i.der np
  have aa : Depth D 0 a 0 a :=
    ⟨by simp,by rw [apply_shift,a₀,zero_smul,sub_zero],a₁⟩
  have r1 := j.mul (jd.mul jd)
  have r2 := aa.mul (i.mul i)
  rw [h] at r1
  have eq := r1.same r2
  have mz : m=0 := by omega
  subst m
  exact ⟨rfl,by rw [j.start,j.base,zero_smul],by rw [sq,sq]; exact h⟩

#print axioms leading
end
end SigmaOrbit
