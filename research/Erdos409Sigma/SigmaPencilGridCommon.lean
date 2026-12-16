import SigmaProjectionIncidence

/-! Vanishing of all maximal minors gives a common kernel over the original domain. -/

namespace SigmaPencilGrid
noncomputable section
open Filter Finset Module MvPolynomial
open scoped Classical
variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
variable {T I J : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
lemma spanning {α : Type} [Nonempty α] (M : α → I → K) :
    ∃ f : I → α, ∀ a : α, ∃ c : I → K, ∀ j, ∑ i,c i*M (f i) j=M a j := by
  obtain ⟨κ,g,_,h,lin⟩ := exists_linearIndependent' K M
  let _ : Finite κ := lin.finite
  let _ := Fintype.ofFinite κ
  have b : Fintype.card κ≤ Fintype.card I := by
    simpa [Module.finrank_pi] using lin.fintype_card_le_finrank
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le b
  let f := Function.extend u g (fun _ => Classical.arbitrary α)
  refine ⟨f,fun a => ?_⟩
  have e : M a∈Submodule.span K (Set.range (M ∘ f)) := by
    have inc : Set.range (M ∘ g)⊆Set.range (M ∘ f) := by
      rintro _ ⟨i,rfl⟩
      exact ⟨u i,by simp [f,u.injective.extend_apply]⟩
    apply Submodule.span_mono inc
    rw [h]
    exact Submodule.subset_span (Set.mem_range_self a)
  obtain ⟨c,k⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp e
  exact ⟨c,fun j => by simpa [Finset.sum_apply] using congrFun k j⟩

lemma common {R : Type} [CommRing R] [IsDomain R] [Nonempty J]
    (W : J → I → R) (h : ∀ g : I → J,(Matrix.of fun i j => W (g i) j).det=0) :
    ∃ v : I → R,v≠0 ∧ ∀ k,∑ j,v j*W k j=0 := by
  let f := algebraMap R (FractionRing R)
  let M := fun k j => f (W k j)
  obtain ⟨e,w⟩ := spanning M
  obtain ⟨v,n,r⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (h e)
  refine ⟨v,n,fun k => ?_⟩
  obtain ⟨c,l⟩ := w k
  apply IsFractionRing.injective R (FractionRing R)
  rw [map_sum,map_zero]
  simp only [map_mul]
  change ∑ j,f (v j)*M k j=0
  simp_rw [mul_comm (f (v _)),←l,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [←Finset.mul_sum]
  apply mul_eq_zero_of_right
  have u : ∑ j,W (e i) j*v j=0 := congrFun r i
  simpa only [M,map_sum,map_mul,map_zero] using congrArg f u

#print axioms spanning
#print axioms common
end
end SigmaPencilGrid
