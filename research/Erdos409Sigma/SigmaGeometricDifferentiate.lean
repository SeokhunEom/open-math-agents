import SigmaGeometricRestriction

/-! Differentiate in the direction fixing the base and cancel one factor of the next prime. -/

namespace SigmaGeometric
noncomputable section
open scoped Classical
open SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {V W : Submodule F K} {A : Subalgebra F K}
variable {x a y b : K} {n : ℕ}
variable {L : SigmaWeight.Bracket F K}

lemma kill_sum (e : D x=0) (n : ℕ) : D (∑ i ∈ Finset.range n,x^i)=0 := by
  have p (i : ℕ) : D (x^i)=0 := by
    induction i with
    | zero => rw [pow_zero,D.map_one_eq_zero]
    | succ i h => rw [pow_succ,D.leibniz,e,h,smul_zero,smul_zero,zero_add]
  rw [map_sum]
  simp [p]

lemma differentiate [CharZero F] (j : L.act a x=y)
    (h : a*(∑ i ∈ Finset.range n,x^i)=1+b*y^2) (z : y≠0) :
    (∑ i ∈ Finset.range n,x^i)=-(L.act x b)*y+2*b*L.act y x := by
  have g := congrArg (L.act x) h
  rw [Derivation.leibniz,kill_sum (L.self x),L.skew x a,j,smul_zero,zero_add,
    map_add,Derivation.map_one_eq_zero,zero_add,Derivation.leibniz,sq,Derivation.leibniz,
    L.skew x y] at g
  simp only [smul_eq_mul] at g
  apply mul_left_cancel₀ z
  linear_combination -g

#print axioms kill_sum
#print axioms differentiate
end
end SigmaGeometric
