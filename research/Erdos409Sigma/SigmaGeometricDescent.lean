import SigmaGeometricInverse
import SigmaGeometricDifferentiate

/-! The inverse produced on a stable subalgebra belongs to it in the ambient field. -/

namespace SigmaGeometric
noncomputable section
open scoped Classical
open SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {V W : Submodule F K} {A : Subalgebra F K}
variable {x a y b : K} {n : ℕ}
variable {L : SigmaWeight.Bracket F K}

lemma descent [CharZero F] [FiniteDimensional F V]
    (s : ∀ z∈A,D z∈A) (i : V ≤ A.toSubmodule) (v : ∀ z∈V,D z∈V)
    (k : x∈V) (w : a∈V) (m : b∈A) (l : y∈A) (t : 2< n)
    (h : a*(∑ i ∈ Finset.range n,x^i)=1+b*y^2) (r : D y=0)
    {u z : K} (pu : u∈A) (pz : z∈A) (e : (∑ i ∈ Finset.range n,x^i)=u*y+z*D x) :
    y⁻¹∈A := by
  let X : A := ⟨x,i k⟩
  let Y : A := ⟨y,l⟩
  let B : A := ⟨b,m⟩
  let C : A := ⟨a,i w⟩
  let U : A := ⟨u,pu⟩
  let Z : A := ⟨z,pz⟩
  let H := V.comap A.val.toLinearMap
  have : FiniteDimensional F H := finite
  have p : ∀ z∈H,restrict s z∈H := fun z hz => v z hz
  have g : IsUnit Y := by
    refine unit (x:=X) (a:=C) (b:=B) (u:=U) (z:=Z) p k w t ?_ (Subtype.ext r) ?_
    · apply (show Function.Injective A.val from fun _ _ hh => Subtype.ext hh)
      simp only [map_mul,map_add,map_sum,map_pow,map_one]
      exact h
    apply (show Function.Injective A.val from fun _ _ hh => Subtype.ext hh)
    simp only [map_sum,map_pow,map_add,map_mul]
    exact e
  obtain ⟨d,q⟩ := isUnit_iff_exists_inv.mp g
  have a₁ : y*d.val=1 := congrArg Subtype.val q
  rw [inv_eq_of_mul_eq_one_right a₁]
  exact d.property

#print axioms descent
end
end SigmaGeometric
