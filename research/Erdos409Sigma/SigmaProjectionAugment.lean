import SigmaProjectionAxes

/-! Adjoin two derivative rows at one point to get a square nonsingular matrix. -/

namespace SigmaProjection
noncomputable section
open Filter Finset IntermediateField Module OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open scoped Classical
variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
variable {I J B : Type} {x : Bool → L} {v : J → L}
variable [CharZero E] {φ : I → L →ₐ[K] E} {G : IntermediateField K E}
variable [Fintype I] [DecidableEq I] {f : I → L}

variable {D : I → Bool → Derivation K E E} {s t : Bool × I → E}

def augmented (W : I → I ⊕ Bool → E) (D : I → Bool → Derivation K E E) (i : I) :
    I ⊕ Bool → I ⊕ Bool → E :=
  Sum.elim W (fun b => D i b ∘ W i)

theorem tangent (a : Generic x φ) (c : Closed K L) (h : Axes x φ D)
    (u : LinearIndependent K (tuple f x)) (m : ∀ j,tuple f x j∈Surface K x)
    (o : ∃ j,f j=1) (i : I) :
    LinearIndependent E (augmented (evaluate φ f x) D i) := by
  rw [Fintype.linearIndependent_iff]
  intro b e
  have z : ∀ j,j≠i → b (.inl j)=0 := by
    intro j n
    apply isolate (others x φ j).acl _ (.inl j) (row a c j u m) _ b e
    rintro (k|k) v t
    · exact off (fun p => v (congrArg _ p)) (m t)
    apply acl_mono _ (h.moves i k (m t))
    apply adjoin.mono
    rintro _ ⟨w,rfl⟩
    exact ⟨(⟨i,n.symm⟩,w),rfl⟩
  have w (t : I ⊕ Bool) :
      b (.inl i)*φ i (tuple f x t)+∑ k,b (.inr k)*D i k (φ i (tuple f x t))=0 := by
    have r := congrFun e t
    rw [Finset.sum_apply,Fintype.sum_sum_type,Finset.sum_eq_single i] at r
    · exact r
    · intro j _ n
      rw [z j n,zero_smul]
      rfl
    · simp
  have g : b (.inl i)=0 := by
    obtain ⟨j,t⟩ := o
    simpa [tuple,t] using w (.inl j)
  rintro (j|k)
  · by_cases n : j=i
    · rwa [n]
    exact z j n
  have l := w (.inr k)
  simp [tuple,g,h i] at l
  exact l

#print axioms tangent
end
end SigmaProjection
