import SigmaProjectionRow

/-! An independent row over the other entries cannot occur nontrivially in a square matrix kernel. -/

namespace SigmaProjection
noncomputable section
open Filter Finset IntermediateField Module OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Transcendence.FieldDerivation
open scoped Classical
variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
variable {I J B : Type} {x : Bool → L} {v : J → L}
variable [CharZero E] {φ : I → L →ₐ[K] E} {G : IntermediateField K E}

omit [CharZero E] in
lemma isolate [Fintype J] (D : IntermediateField K E) (w : J → J → E) (i : J)
    (v : LinearIndependent D (w i)) (g : ∀ j,j≠i → ∀ t,w j t ∈ D)
    (b : J → E) (r : ∑ j,b j • w j=0) : b i=0 := by
  by_contra e
  let c : {j : J // j≠i} → E := fun j => -(b j.val / b i)
  let H := Submodule.span D (Set.range c)
  have m (t : J) : w i t ∈ H := by
    have s := congrFun r t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at s
    rw [←add_sum_erase _ _ (mem_univ i)] at s
    have a : w i t=∑ j∈univ.erase i,-(b j/b i)*w j t := by
      apply mul_left_cancel₀ e
      rw [Finset.mul_sum]
      calc
        _ = -(∑ j∈univ.erase i,b j*w j t) := eq_neg_of_add_eq_zero_left s
        _ = _ := by
          rw [←sum_neg_distrib]
          apply sum_congr rfl
          intro j _
          field_simp
    rw [a]
    apply H.sum_mem
    intro j h
    have n := (mem_erase.mp h).1
    have b' : c ⟨j,n⟩∈H := Submodule.subset_span (Set.mem_range_self _)
    rw [mul_comm]
    exact H.smul_mem (⟨_,g j n t⟩:D) b'
  have p : LinearIndependent D (fun j => (⟨_,m j⟩:H)) :=
    LinearIndependent.of_comp H.subtype v
  have : Module.Finite D H := Module.Finite.span_of_finite D (Set.finite_range c)
  have h := p.fintype_card_le_finrank.trans (finrank_range_le_card (R:=D) c)
  exact (Fintype.card_subtype_lt (p:=fun j => j≠i) (x:=i) (by simp)).not_ge h

#print axioms isolate
end
end SigmaProjection
