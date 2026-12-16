import SigmaOrbitPositive

/-! The nilpotent case forces the cofactor to be quadratic in the flow parameter. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma nil_fixed (h : D x=0) : x∈part D 0 := by
  by_cases z : x=0
  · rw [z];exact Submodule.zero_mem _
  exact (constant 0 h z).member

variable [CharZero F]

lemma nil_mul (h : x∈part D 0) (k : y∈part D 0) : x*y∈part D 0 := by
  simpa only [zero_add] using pair_mem h k

lemma nil_of_mul (g : x∈pool D) (i : x≠0) (h : y∈part D 0) (k : y≠0)
    (e : x*y∈part D 0) : x∈part D 0 := by
  obtain ⟨c⟩ := expansion g
  obtain ⟨o,j⟩ := grading c.support
  have go {s : F →+ ℚ} {p : F} {v : K} (b : Head D s x p v) : p=0 := by
    have w : Head D s y 0 y := ⟨h,k,by simp⟩
    have z : Head D s (x*y) 0 (x*y) := ⟨e,mul_ne_zero i k,by simp⟩
    simpa using ((b.mul w).same z).1
  obtain ⟨p,hp,r,m⟩ := c.big i j
  obtain ⟨q,_,t,n⟩ := c.small i j
  have eq : q=p := (go t).trans (go r).symm
  have one (z) (hz : z∈c.support) := j hz hp
    (le_antisymm (m z hz) (by rw [←eq];exact n z hz))
  have a := r.member
  rw [←c.only hp one,go r] at a
  exact a

lemma second_order (e : b*(D x)^2=a*x^2+z) (h : D a=0) (k : D z=0)
    (a₀ : a≠0) (m : b∈pool D) (b₁ : b≠0) (v : Depth D 0 x (n+1) w) :
    D (D (D b))=0 := by
  have l := v.zero_step
  have u := nil_mul l.mem l.mem
  rw [←sq] at u
  have t := nil_mul v.mem v.mem
  rw [←sq] at t
  have s := nil_of_mul m b₁ u (pow_ne_zero _ l.input_ne)
    (by rw [e]; exact Submodule.add_mem _ (nil_mul (nil_fixed h) t) (nil_fixed k))
  obtain ⟨j,y,f⟩ := depth s b₁
  have r := f.mul (l.mul l)
  have a' : Depth D 0 a 0 a :=
    ⟨by simp,by rw [apply_shift,h,zero_smul,sub_zero],a₀⟩
  have s' := a'.mul (v.mul v)
  rw [zero_add,zero_add,zero_add] at s'
  rw [zero_add,zero_add,←sq,e] at r
  rw [←sq] at s'
  have i : j=2 := by
    by_cases j₀ : j+(n+n)=0
    · rw [j₀] at r
      have d := r.base
      rw [← r.start,map_add,k,add_zero,zero_smul] at d
      exact (s'.zero_step.input_ne d).elim
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero j₀
    rw [hi] at r
    have d := r.zero_step
    rw [map_add,k,add_zero] at d
    have : i=n+1+n := d.same s'.zero_step
    omega
  subst j
  rw [f.zero_step.zero_step.start,f.base,zero_smul]

#print axioms nil_fixed
#print axioms nil_mul
#print axioms nil_of_mul
#print axioms second_order
end
end SigmaOrbit
