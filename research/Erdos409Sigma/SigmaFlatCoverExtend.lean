import SigmaFlatCoverWitness

/-! A new block lying outside one hyperplane for every earlier subfamily keeps the general position bound. -/

namespace SigmaFlatCover
noncomputable section
open Finset Filter Module
open scoped Classical
variable {I V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable {E : I → V →ₗ[ℚ] ℚ} {x : V} {S T : Finset I} {L D B n m : ℕ}
variable {A U : Finset (Finset I)}

def Avoids (E : I → V →ₗ[ℚ] ℚ) (A : Finset (Finset I)) (S : Finset I) :=
  ∀ U ⊆ A,Has E U → ∃ x ∈ ker E U,∀ i ∈ S,E i x ≠ 0

lemma General.insert (e : General E A) (g : Avoids E A S) (s : S.Nonempty) :
    General E (insert S A) := by
  intro U h k
  by_cases a : S ∈ U
  · let T := U.erase S
    have v : T ⊆ A := fun R r =>
      (mem_insert.mp (h (mem_erase.mp r).2)).resolve_left (mem_erase.mp r).1
    have y : rows U = S ∪ rows T := by
      conv_lhs => rw [← insert_erase a]
      exact together
    have w : ker E U ≤ ker E T := shrinks (by rw [y];exact subset_union_right)
    obtain ⟨x,z,f⟩ := k
    have t : Has E T := ⟨x,z,w f⟩
    obtain ⟨b,m,d⟩ := g T v t
    obtain ⟨i,p⟩ := s
    have l : ker E U < ker E T :=
      lt_of_le_not_ge w fun u => d i p (u m i (by rw [y];exact mem_union_left _ p))
    have r := Submodule.finrank_lt_finrank_of_lt l
    have c := e T v t
    have q : T.card+1 = U.card := card_erase_add_one a
    omega
  exact e U (fun R r => (mem_insert.mp (h r)).resolve_left (fun f => a (f ▸ r))) k

omit [FiniteDimensional ℚ V] in
lemma Avoids.disjoint (g : Avoids E A S) (h : ∀ T ∈ A,Has E {T}) (b : T ∈ A) :
    Disjoint S T := by
  obtain ⟨x,f,d⟩ := g {T} (singleton_subset_iff.mpr b) (h T b)
  exact disjoint_left.mpr (fun i p r => d i p (f i (by simpa [rows] using r)))

#print axioms General.insert
#print axioms Avoids.disjoint
end
end SigmaFlatCover
