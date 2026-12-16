import SigmaPaintBalance

/-! Extend a basis in a prescribed set to a full basis and transfer independence to the original rows. -/

namespace SigmaPaint
noncomputable section
open Matrix Module Finset
open scoped Classical
variable {I J T : Type} [Fintype J]

lemma transfer (V : I → J → F) (W : I → J → ℚ)
    (hc : ⊤ ≤ Submodule.span F (Set.range V))
    (h : ∀ f : J → I, LinearIndependent F (V ∘ f) → LinearIndependent ℚ (W ∘ f))
    (S : Set I) :
    finrank F (Submodule.span F (V '' S)) ≤ finrank ℚ (Submodule.span ℚ (W '' S)) := by
  obtain ⟨v,hv,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq F (V '' S)
  have hv' : Set.range v ⊆ Set.range V := by
    rintro _ ⟨j,rfl⟩
    exact Set.mem_range_of_mem_image V S (hv j)
  let B := Basis.extendLe hi.linearIndepOn_id hv' hc
  have f0 (j : hi.linearIndepOn_id.extend hv') :
      ∃ i, V i = B j ∧ (B j ∈ V '' S → i ∈ S) := by
    by_cases m : B j ∈ V '' S
    · obtain ⟨i,l,w⟩ := m
      exact ⟨i,w,fun _ => l⟩
    obtain ⟨i,l⟩ := Basis.extendLe_subset hi.linearIndepOn_id hv' hc (Set.mem_range_self j)
    exact ⟨i,l,fun t => (m t).elim⟩
  choose f hf hf' using f0
  let e := Fintype.equivOfCardEq (by
    simpa only [Module.finrank_pi] using Module.finrank_eq_card_basis B :
    Fintype.card J = Fintype.card (hi.linearIndepOn_id.extend hv'))
  have u : LinearIndependent ℚ (W ∘ f ∘ e) := by
    apply h
    have q : V ∘ f ∘ e = B ∘ e := funext fun j => hf (e j)
    rw [q]
    exact B.linearIndependent.comp e e.injective
  have hi' (j) : v j ∈ Set.range B :=
    Basis.subset_extendLe hi.linearIndepOn_id hv' hc (Set.mem_range_self j)
  choose a ha using hi'
  have t : Function.Injective a := fun i j w => hi.injective
    ((ha i).symm.trans ((congrArg B w).trans (ha j)))
  have wi := u.comp (e.symm ∘ a) (e.symm.injective.comp t)
  have y : Set.range ((W ∘ f ∘ e) ∘ (e.symm ∘ a)) ⊆ W '' S := by
    rintro _ ⟨j,rfl⟩
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
    exact ⟨_,hf' (a j) ((ha j).symm ▸ hv j),rfl⟩
  have z := Submodule.finrank_mono (Submodule.span_mono (R := ℚ) y)
  rwa [finrank_span_eq_card wi,Fintype.card_fin] at z

#print axioms transfer
end
end SigmaPaint
