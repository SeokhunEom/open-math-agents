import SigmaOrbitOrder

/-! A nonzero scalar translate of a nonconstant eigenvector cannot be a square in the fraction field, even up to a constant. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma shift_ne (h : D x=p • x) (nx : x≠0) (np : p≠0) (k : D y=0) : x+y≠0 := by
  intro e
  have a := congrArg D e
  rw [map_zero,map_add,h,k,add_zero] at a
  exact smul_ne_zero np nx a

variable [CharZero F] [IsAlgClosed F]

theorem nonsquare (h : D x=p • x) (nx : x≠0) (np : p≠0) (k : D y=0)
    (ny : y≠0) (v : D z=0) (nz : z≠0) (i : w∈pool D) (j : r∈pool D)
    (e : (x+y)*r^2=z*w^2) : r=0 ∧ w=0 := by
  have m : x+y∈pool D := Submodule.add_mem _ (eigen_mem h) (fixed k)
  have t : r=0 := by
    by_contra o
    have u : w≠0 := fun a => (mul_ne_zero (shift_ne h nx np k)
      (pow_ne_zero 2 o)) (by rw [e,a]; ring)
    obtain ⟨P,l,pl⟩ := place m (fun _ b => translated h nx np k ny b)
    obtain ⟨s,g⟩ := l.first j o
    obtain ⟨t,f⟩ := l.first i u
    have a : Vanishes D P (x+y) 1 := by
      refine ⟨?_,?_⟩
      · intro b p
        have : b=0 := by omega
        subst b
        exact pl
      rw [Function.iterate_one,map_add,k,h,add_zero]
      intro a
      apply l.unit h nx
      simpa only [inv_smul_smul₀ np] using l.smul p⁻¹ a
    have c : Vanishes D P z 0 := ⟨by simp,l.scalar v nz⟩
    have d := a.mul l m (product_mem j j) (g.mul l j j g)
    have b := c.mul l (fixed v) (product_mem i i) (f.mul l i i f)
    rw [← sq,e,sq] at d
    have := d.unique b
    omega
  exact ⟨t,eq_zero_of_pow_eq_zero (show w^2=0 from (mul_eq_zero.mp
    (show z*w^2=0 by rw [← e,t]; ring)).resolve_left nz)⟩

#print axioms shift_ne
#print axioms nonsquare
end
end SigmaOrbit
