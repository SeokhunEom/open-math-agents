import SigmaCorrespondenceZeroSets
import SigmaCorrespondenceQuotients

/-! Equal kernels determine a graph containing every pair of evaluations. -/

namespace SigmaCorrespondence
noncomputable section
open Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {R : Type} [CommRing R] {f g : R →+* L} {x y z x' y' z' : L}
variable {P : Path F} {u v : ℤ} {m n : ℕ} {G : Graph L}

lemma relates.inv (e : zeros f=zeros g) (a : relates f g x x') : relates f g x⁻¹ x'⁻¹ := by
  obtain ⟨r,s,h,k,rfl,rfl⟩ := a
  have d : f r=0 ↔ g r=0 := Set.ext_iff.mp e r
  by_cases m : f r=0
  · simpa [m,d.mp m] using relates.of f g 0
  exact ⟨s,r,m,mt d.mpr m,by rw [inv_div],by rw [inv_div]⟩

lemma relates.same (e : zeros f=zeros g) (a : relates f g x x') : x=0 ↔ x'=0 := by
  obtain ⟨r,s,h,k,rfl,rfl⟩ := a
  rw [div_eq_zero_iff,div_eq_zero_iff,or_iff_left h,or_iff_left k]
  exact Set.ext_iff.mp e r

def bridge (e : zeros f=zeros g) : Graph L where
  rel := relates f g
  zero := by simpa using relates.of f g 0
  one := by simpa using relates.of f g 1
  add := relates.add
  mul := relates.mul
  neg := relates.neg
  inv := relates.inv e
  same := relates.same e

lemma cross (e : zeros f=zeros g) (x : R) : bridge e (f x) (g x) := relates.of f g x

#print axioms relates.inv
#print axioms relates.same
#print axioms cross
end
end SigmaCorrespondence
