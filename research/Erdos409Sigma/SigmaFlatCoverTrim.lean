import SigmaFlatCoverKernel

/-! Pass to a large subset on which a hyperplane either contains every row or takes at most one part in twice the capture constant. -/

namespace SigmaFlatCover
noncomputable section
open Finset Filter Module
open scoped Classical
variable {I V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable {E : I → V →ₗ[ℚ] ℚ} {x : V} {S T : Finset I} {L D B n m : ℕ}
variable {A U : Finset (Finset I)}

lemma refine_set (l : 0 < L)
    (h : finrank ℚ V ≤ finrank ℚ (vanishing E S)+n)
    (g : B*(2*L)^n ≤ S.card) :
    ∃ T ⊆ S,B ≤ T.card ∧ Clean E L T := by
  induction n generalizing S with
  | zero =>
    refine ⟨S,Subset.rfl,by simpa using g,fun x t => ?_⟩
    have d := (grows t).trans_le (Submodule.finrank_le _)
    omega
  | succ n ih =>
    by_cases t : Clean E L S
    · exact ⟨S,Subset.rfl,(Nat.le_mul_of_pos_right _ (by positivity)).trans g,t⟩
    unfold Clean at t
    push Not at t
    obtain ⟨x,e,w⟩ := t
    have r := grows e
    rw [pow_succ,←mul_assoc] at g
    rw [mul_comm (2*L)] at w
    obtain ⟨T,b,p,f⟩ := ih (S:=cut E S x) (by omega)
      (le_of_lt (lt_of_mul_lt_mul_right (g.trans_lt w) (by positivity)))
    exact ⟨T,b.trans (filter_subset ..),p,f⟩

lemma trimmed (l : 0 < L) (h : B*(2*L)^finrank ℚ V ≤ S.card) (E : I → V →ₗ[ℚ] ℚ) :
    ∃ T ⊆ S,B ≤ T.card ∧ T.card ≤ B*(2*L)^finrank ℚ V ∧ Clean E L T := by
  obtain ⟨R,k,y⟩ := exists_subset_card_eq h
  obtain ⟨T,r,p,t⟩ := refine_set (E:=E) l (Nat.le_add_left _ _) y.ge
  exact ⟨T,r.trans k,p,(card_le_card r).trans_eq y,t⟩

omit [FiniteDimensional ℚ V] in
lemma Clean.inside (c : Clean E L S) (h : S.card < L*(cut E S x).card) :
    x ∈ vanishing E S := by
  by_contra v
  have d := c x v
  rw [mul_assoc] at d
  omega

#print axioms refine_set
#print axioms trimmed
#print axioms Clean.inside
end
end SigmaFlatCover
