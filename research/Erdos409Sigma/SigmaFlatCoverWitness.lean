import SigmaFlatCoverKernel

/-! Choose one nonzero common equation for each subfamily admitting one. Any extra block avoiding their zero sets strictly reduces every nontrivial common kernel. -/

namespace SigmaFlatCover
noncomputable section
open Finset Filter Module
open scoped Classical
variable {I V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable {E : I → V →ₗ[ℚ] ℚ} {x : V} {S T : Finset I} {L D B n m : ℕ}
variable {A U : Finset (Finset I)}

def rows (A : Finset (Finset I)) := A.biUnion id

abbrev ker (E : I → V →ₗ[ℚ] ℚ) (A : Finset (Finset I)) := vanishing E (rows A)

def Has (E : I → V →ₗ[ℚ] ℚ) (A : Finset (Finset I)) :=
  ∃ x : V,x≠0 ∧ x ∈ ker E A

def General (E : I → V →ₗ[ℚ] ℚ) (A : Finset (Finset I)) :=
  ∀ U ⊆ A,Has E U → U.card + finrank ℚ (ker E U) ≤ finrank ℚ V

omit [FiniteDimensional ℚ V] in
lemma witnesses (E : I → V →ₗ[ℚ] ℚ) (A : Finset (Finset I)) :
    ∃ W : Finset V,W.card ≤ 2^A.card ∧ 0 ∉ W ∧
      ∀ U ⊆ A,Has E U → ∃ x ∈ W,x ∈ ker E U := by
  have e (U : Finset (Finset I)) : ∃ x : V,Has E U → x≠0 ∧ x ∈ ker E U := by
    by_cases h : Has E U
    · obtain ⟨x,y⟩ := h
      exact ⟨x,fun _ => y⟩
    exact ⟨0,fun p => (h p).elim⟩
  choose f h using e
  refine ⟨(A.powerset.filter (Has E)).image f,
    card_image_le.trans ((card_filter_le ..).trans_eq (card_powerset _)),?_,?_⟩
  · intro v
    obtain ⟨U,t,g⟩ := mem_image.mp v
    exact (h U (mem_filter.mp t).2).1 g
  intro U s v
  exact ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mem_powerset.mpr s,v⟩),(h U v).2⟩

omit [FiniteDimensional ℚ V] in
lemma together : rows (insert S A) = S ∪ rows A := by
  simp [rows]

#print axioms witnesses
#print axioms together
end
end SigmaFlatCover
