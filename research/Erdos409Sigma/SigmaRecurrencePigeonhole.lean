import SigmaRecurrenceAnnihilator

/-! A bounded integer vector sequence has two equal subset sums as soon as the number of subsets beats the sum box. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}

lemma collision {B : ℕ} (f : ℕ → Fin d → ℕ) (b : ∀ i < m,∀ j,f i j ≤ B)
    (h : (m*B+1)^d < 2^m) :
    ∃ S : Finset ℕ,∃ R : Finset ℕ,S ⊆ range m ∧ R ⊆ range m ∧ S≠R ∧
      ∀ j,∑ i ∈ S,f i j=∑ i ∈ R,f i j := by
  let W := (range m).powerset
  have t (s : ↥W) : s.val ⊆ range m := mem_powerset.mp s.property
  let v : ↥W → (Fin d → Fin (m*B+1)) := fun s j =>
    ⟨∑ i ∈ s.val,f i j,by
      apply Nat.lt_succ_of_le
      apply (sum_le_sum (fun i g => b i (mem_range.mp (t s g)) j)).trans
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_card (t s)).trans_eq (card_range _))⟩
  have k : Fintype.card (Fin d → Fin (m*B+1)) < Fintype.card ↥W := by
    simpa [W,Fintype.card_fun] using h
  obtain ⟨s,u,r,e⟩ := Fintype.exists_ne_map_eq_of_card_lt v k
  exact ⟨s.val,u.val,t s,t u,fun y => r (Subtype.ext y),
    fun j => congrArg Fin.val (congrFun e j)⟩

#print axioms collision
end
end SigmaRecurrence
