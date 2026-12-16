import SigmaRecurrenceRelation
import SigmaRecurrencePigeonhole

/-! An orbit of a rational matrix in a small integer box has a fixed power of its difference operator annihilating the tail. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
abbrev Space (d : ℕ) := Fin d → ℚ
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}

def Box (M : Module.End ℚ (Space d)) (x : Space d) (m B : ℕ) :=
  ∀ k < m,∀ j,∃ a : ℕ,a ≤ B ∧ ((M^k) x) j = (a:ℚ)

lemma Box.kill (b : Box M x (tests d*m) B)
    (h : (m*B+1)^d < 2^m) :
    (M^d * (M^period d-1)^d) x = 0 := by
  have o : Order d M x := by
    refine ⟨M.charpoly,M.charpoly_monic.ne_zero,?_,?_⟩
    · simp [LinearMap.charpoly_natDegree,Space]
    rw [LinearMap.aeval_self_charpoly,LinearMap.zero_apply]
  apply generalized o
  intro i p v
  have t (k : ℕ) (j : Fin d) :
      ∃ a : ℕ,k < m → a ≤ B ∧ ((M^(i*k)) x) j = (a:ℚ) := by
    by_cases e : k < m
    · obtain ⟨a,r⟩ := b (i*k) ((Nat.mul_lt_mul_of_pos_left e p).trans_le
        (Nat.mul_le_mul_right _ v)) j
      exact ⟨a,fun _ => r⟩
    exact ⟨0,fun w => (e w).elim⟩
  choose f g using t
  obtain ⟨S,R,u,w,y,e⟩ := collision f (fun k a j => (g k j a).1) h
  apply relation M i y
  funext j
  have z (A : Finset ℕ) (k : A ⊆ range m) :
      (∑ l ∈ A,(M^(i*l)) x) j = ((∑ l ∈ A,f l j:ℕ):ℚ) := by
    rw [Finset.sum_apply,Nat.cast_sum]
    exact sum_congr rfl (fun l d => (g l j (mem_range.mp (k d))).2)
  rw [z S u,z R w,e]

#print axioms Box.kill
end
end SigmaRecurrence
