import SigmaOrbitPacket

/-! Units in the differential algebra are eigenvectors. Translating a nonconstant eigenvector by a scalar gives a nonunit. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]

lemma eigen (hx : x ∈ pool D) (hy : y ∈ pool D) (e : x*y=1) :
    ∃ p : F,D x=p • x := by
  obtain ⟨p,g,h⟩ := ends hx hy e
  obtain ⟨m,u,b⟩ := depth g (left_ne_zero_of_mul_eq_one e)
  obtain ⟨n,v,c⟩ := depth h (right_ne_zero_of_mul_eq_one e)
  have f := b.mul c
  rw [e,add_neg_cancel] at f
  have t : Depth D 0 1 0 1 := ⟨by simp,by simp,one_ne_zero⟩
  have z := f.same t
  have i : m=0 := by omega
  subst m
  exact ⟨p,b.start.symm ▸ b.base⟩

lemma translated (h : D x=p • x) (nx : x ≠ 0) (np : p≠0) (k : D y=0)
    (ny : y≠0) (v : z∈pool D) : (x+y)*z ≠ 1 := by
  intro e
  have b : Depth D p x 0 x :=
    ⟨by simp,by rw [apply_shift,h,sub_self],nx⟩
  have m : x+y∈pool D := Submodule.add_mem _ (include_part b.mem) (fixed k)
  obtain ⟨q,t⟩ := eigen m v e
  rw [map_add,k,add_zero,h] at t
  have j := congrArg D t
  rw [D.map_smul,D.map_smul,map_add,h,k,add_zero] at j
  have a : p=q := (smul_left_injective F (smul_ne_zero np nx)) j
  subst q
  rw [smul_add] at t
  exact smul_ne_zero np ny (add_left_cancel (show p • x + p • y = p • x+0 from
    t.symm.trans (add_zero _).symm))

omit [CharZero F] in
lemma inv_eigen (h : D x=p • x) : D (x⁻¹)=(-p) • x⁻¹ := by
  by_cases u : x=0
  · simp [u]
  apply mul_left_cancel₀ u
  have a := D.leibniz x (x⁻¹)
  rw [mul_inv_cancel₀ u,D.map_one_eq_zero,smul_eq_mul,smul_eq_mul,h,
    Algebra.smul_def] at a
  rw [Algebra.smul_def,map_neg]
  linear_combination -a

#print axioms eigen
#print axioms translated
#print axioms inv_eigen
end
end SigmaOrbit
