import SigmaProjectionCopies

/-! Isolate one row of the independent copies and keep the other rows in a separate field. -/

namespace SigmaProjection
noncomputable section
open Filter Finset IntermediateField Module OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open scoped Classical
variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
variable {I J B : Type} {x : Bool → L} {v : J → L}
variable [CharZero E] {φ : I → L →ₐ[K] E} {G : IntermediateField K E}

abbrev Surface (K : Type) [Field K] [Algebra K L] (x : Bool → L) :=
  (adjoin K (Set.range x)).acl

def Generic (x : Bool → L) (φ : I → L →ₐ[K] E) :=
  AlgebraicIndependent K (fun t : I × Bool => φ t.1 (x t.2))

def others (x : Bool → L) (φ : I → L →ₐ[K] E) (i : I) :=
  adjoin K (Set.range (fun t : {j : I // j≠i} × Bool => φ t.1.val (x t.2)))

omit [CharZero E] in
lemma off {i j : I} (e : j≠i) {z : L} (m : z∈Surface K x) :
    φ j z ∈ (others x φ i).acl := by
  have h : φ j z ∈ ((adjoin K (Set.range x)).map (φ j)).acl :=
    (map_mem_acl _).mpr m
  rw [adjoin_map] at h
  apply acl_mono _ h
  apply adjoin.mono
  rintro y ⟨_,⟨b,rfl⟩,rfl⟩
  exact ⟨(⟨j,e⟩,b),rfl⟩

omit [CharZero E] in
lemma own (a : Generic x φ) (i : I) :
    AlgebraicIndependent (others x φ i) (φ i ∘ x) := by
  let g : ({j : I // j≠i} × Bool) ⊕ Bool → I × Bool :=
    Sum.elim (fun t => (t.1.val,t.2)) (Prod.mk i)
  have u : Function.Injective g := by
    rintro (⟨⟨j,n⟩,b⟩|b) (⟨⟨k,m⟩,c⟩|c) <;>
      simp [g,eq_comm]
    · exact fun h => (n h.symm).elim
    exact fun h => (m h.symm).elim
  refine (ai_sum_iff (b:=φ i ∘ x) (a:=fun t : {j : I // j≠i} × Bool =>
    φ t.1.val (x t.2))).mp ?_ |>.2
  have t := AlgebraicIndependent.comp a g u
  convert! t using 1
  funext y
  cases y <;> rfl

#print axioms off
#print axioms own
end
end SigmaProjection
