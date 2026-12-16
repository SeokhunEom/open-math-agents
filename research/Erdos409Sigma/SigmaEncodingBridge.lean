import SigmaExtendedRecurrence

/-! Agreement in a common overfield gives a partial field isomorphism of the ambient coordinates. -/

namespace SigmaEncoding
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaExtended (Route Match Types)
open SigmaCorrespondence (Triple asForm asForm_ne put_form)
open SigmaTilt (put)
variable {L M : Type} [Field L] [Field M] {F K : Subfield L}
variable {B H : IntermediateField K L} {P : Route F} {u v : ℤ} {n m : ℕ}

variable [Algebra K M]

def join (f g : B →ₐ[K] M) : SigmaCorrespondence.Graph L where
  rel x y := ∃ a b : B, (a:L)=x ∧ (b:L)=y ∧ f a=g b
  zero := ⟨0,0,rfl,rfl,by rw [map_zero,map_zero]⟩
  one := ⟨1,1,rfl,rfl,by rw [map_one,map_one]⟩
  add := by
    rintro _ _ _ _ ⟨a,b,rfl,rfl,e⟩ ⟨c,d,rfl,rfl,k⟩
    exact ⟨a+c,b+d,rfl,rfl,by rw [map_add,map_add,e,k]⟩
  mul := by
    rintro _ _ _ _ ⟨a,b,rfl,rfl,e⟩ ⟨c,d,rfl,rfl,k⟩
    exact ⟨a*c,b*d,rfl,rfl,by rw [map_mul,map_mul,e,k]⟩
  neg := by
    rintro _ _ ⟨a,b,rfl,rfl,e⟩
    exact ⟨-a,-b,rfl,rfl,by rw [map_neg,map_neg,e]⟩
  inv := by
    rintro _ _ ⟨a,b,rfl,rfl,e⟩
    exact ⟨a⁻¹,b⁻¹,rfl,rfl,by rw [map_inv₀,map_inv₀,e]⟩
  same := by
    rintro _ _ ⟨a,b,rfl,rfl,e⟩
    change (a:L)=((0:B):L) ↔ (b:L)=((0:B):L)
    rw [Subtype.coe_inj,Subtype.coe_inj,←map_eq_zero f,e,map_eq_zero g]

lemma fixes (f g : B →ₐ[K] M) : (join f g).Fixes K := by
  intro x h
  let a : K := ⟨x,h⟩
  exact ⟨algebraMap K B a,algebraMap K B a,rfl,rfl,by rw [f.commutes,g.commutes]⟩

#print axioms join
#print axioms fixes
end
end SigmaEncoding
