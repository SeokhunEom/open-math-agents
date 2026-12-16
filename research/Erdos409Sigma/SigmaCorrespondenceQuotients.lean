import SigmaCorrespondenceDeterminism

/-! Fractions in two specializations of the same ring give a field correspondence. -/

namespace SigmaCorrespondence
noncomputable section
open Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {R : Type} [CommRing R] {f g : R →+* L} {x y z x' y' z' : L}
variable {P : Path F} {u v : ℤ} {m n : ℕ} {G : Graph L}

def relates (f g : R →+* L) (x y : L) :=
  ∃ a b : R,f b ≠ 0 ∧ g b ≠ 0 ∧ x=f a/f b ∧ y=g a/g b

lemma relates.of (f g : R →+* L) (a : R) : relates f g (f a) (g a) :=
  ⟨a,1,by simp,by simp,by simp,by simp⟩

lemma relates.add (a : relates f g x x') (b : relates f g y y') :
    relates f g (x+y) (x'+y') := by
  obtain ⟨r,s,h,k,rfl,rfl⟩ := a
  obtain ⟨u,v,w,t,rfl,rfl⟩ := b
  refine ⟨r*v+u*s,s*v,by rw [map_mul]; exact mul_ne_zero h w,
    by rw [map_mul];exact mul_ne_zero k t,?_,?_⟩ <;>
    simp only [map_add,map_mul] <;> field_simp

lemma relates.mul (a : relates f g x x') (b : relates f g y y') :
    relates f g (x*y) (x'*y') := by
  obtain ⟨r,s,h,k,rfl,rfl⟩ := a
  obtain ⟨u,v,w,t,rfl,rfl⟩ := b
  exact ⟨r*u,s*v,by rw [map_mul]; exact mul_ne_zero h w,by rw [map_mul]; exact mul_ne_zero k t,
    by rw [map_mul,map_mul,div_mul_div_comm],by rw [map_mul,map_mul,div_mul_div_comm]⟩

lemma relates.neg (a : relates f g x x') : relates f g (-x) (-x') := by
  obtain ⟨r,s,h,k,rfl,rfl⟩ := a
  exact ⟨-r,s,h,k,by rw [map_neg,neg_div],by rw [map_neg,neg_div]⟩

#print axioms relates.of
#print axioms relates.add
#print axioms relates.mul
#print axioms relates.neg
end
end SigmaCorrespondence
