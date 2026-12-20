import SigmaGeometricDescent

/-! A square transition with a geometric sum of any degree at least two forces the inverse of the bracket. -/

namespace SigmaGeometric
noncomputable section
open scoped Classical
open SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {V W : Submodule F K} {A : Subalgebra F K}
variable {x a y b : K} {n : ℕ}
variable {L : SigmaWeight.Bracket F K}

theorem geometric [CharZero F] [FiniteDimensional F V] (d : Action L V W)
    (p : a∈V) (q : x∈V) (r : b∈W) (t : 2< n) (j : L.act a x=y)
    (h : a*(∑ i ∈ Finset.range n,x^i)=1+b*y^2) (z : y≠0) :
    y⁻¹∈Algebra.adjoin F (W : Set K) := by
  let A := Algebra.adjoin F (W : Set K)
  have inc : W≤ A.toSubmodule := fun _ v => Algebra.subset_adjoin v
  have m : y∈V := j ▸ d.low _ p _ q
  have B : b∈A := inc r
  have Y : y∈A := inc (d.inc m)
  have C : 2∈A := by simpa only [one_add_one_eq_two] using A.add_mem A.one_mem A.one_mem
  have G : -(L.act x b)∈A := A.neg_mem (inc (d.high x q b r))
  exact descent (stableAdjoin (d.high _ m)) (d.inc.trans inc) (d.low _ m) q p B Y t h
    (L.self y) G (A.mul_mem C B) (differentiate j h z)

theorem fourth [CharZero F] [FiniteDimensional F V] (d : Action L V W)
    (o : (1:K)∈V) (p : a∈V) (q : x∈V) (r : b∈W) (j : L.act a x=y)
    (h : b*y^2+1=(a+1)*(x^4+x^3+x^2+x+1)) (z : y≠0) :
    y⁻¹∈Algebra.adjoin F (W : Set K) := by
  refine geometric d (V.add_mem p o) q r (by decide : 2<5) ?_ ?_ z
  · rw [L.skew,map_add,Derivation.map_one_eq_zero,add_zero,L.skew x a,neg_neg,j]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  linear_combination -h

#print axioms geometric
#print axioms fourth
end
end SigmaGeometric
