import SigmaCorrespondenceZeroSets

/-! A finite list of equations suffices to bound the number of kernels. -/

namespace SigmaCorrespondence
noncomputable section
open Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {R : Type} [CommRing R] {f g : R →+* L} {x y z x' y' z' : L}
variable {P : Path F} {u v : ℤ} {m n : ℕ} {G : Graph L}

lemma finite_range [IsDomain R] [UniqueFactorizationMonoid R] {I J : Type} [Finite J]
    (v : I → R[X] →+* L) (h : ∀ i x,v i (C x)=0 → x=0)
    (a : J → R[X]) (b : ∀ i,∃ j,a j ≠ 0 ∧ v i (a j)=0) :
    (Set.range (fun i => zeros (v i))).Finite := by
  let s := {j | a j ≠ 0}
  have k := (Set.toFinite s).biUnion (t:=fun j => kernels L (a j))
    (fun j e => finite_kernels L _ e)
  apply k.subset
  rintro _ ⟨i,rfl⟩
  obtain ⟨j,e,z⟩ := b i
  exact Set.mem_biUnion e ⟨v i,h i,z,rfl⟩

#print axioms finite_range
end
end SigmaCorrespondence
