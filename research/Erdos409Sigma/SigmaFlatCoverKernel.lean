import SigmaReverseLogarithmic

/-! Keep the linear equations vanishing on a sample. Any genuine restriction to another zero set enlarges their space. -/

namespace SigmaFlatCover
noncomputable section
open Finset Filter Module
open scoped Classical
variable {I V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable {E : I → V →ₗ[ℚ] ℚ} {x : V} {S T : Finset I} {L D B n m : ℕ}
variable {A U : Finset (Finset I)}

def vanishing (E : I → V →ₗ[ℚ] ℚ) (S : Finset I) : Submodule ℚ V where
  carrier := {x | ∀ i ∈ S,E i x=0}
  add_mem' := by
    intro x y f g i t
    rw [map_add,f i t,g i t,add_zero]
  zero_mem' := by intro i _; exact map_zero _
  smul_mem' := by
    intro r x f i t
    rw [map_smul,f i t,smul_zero]

def cut (E : I → V →ₗ[ℚ] ℚ) (S : Finset I) (x : V) :=
  S.filter fun i => E i x=0

omit [FiniteDimensional ℚ V] in
lemma shrinks (h : T ⊆ S) : vanishing E S ≤ vanishing E T :=
  fun _ k i j => k i (h j)

lemma grows (h : x ∉ vanishing E S) :
    finrank ℚ (vanishing E S) < finrank ℚ (vanishing E (cut E S x)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_not_ge (shrinks (filter_subset ..))
  exact fun f => h (f (show x ∈ vanishing E (cut E S x) from fun _ k => (mem_filter.mp k).2))

def Clean (E : I → V →ₗ[ℚ] ℚ) (L : ℕ) (S : Finset I) :=
  ∀ x : V,x ∉ vanishing E S → 2*L*(cut E S x).card ≤ S.card

omit [FiniteDimensional ℚ V] in
lemma full {E : I → V →ₗ[ℚ] ℚ} (h : x ∈ vanishing E S) : cut E S x = S :=
  filter_true_of_mem (fun i g => h i g)

#print axioms shrinks
#print axioms grows
#print axioms full
end
end SigmaFlatCover
