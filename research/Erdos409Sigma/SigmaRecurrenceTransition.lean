import SigmaRecurrenceIdentities
import SigmaRecurrenceTable

/-! The recurrence tables satisfy the transition as an identity, with translation by one after a full period. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}
variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}
open SigmaTranslatedPrime (state phi Large Cycle)
variable {F G : ℚ[X]} {A Q : ℕ → ℚ[X]} {i j : ℕ}

lemma Table.state_eval (u : Table d p k a A) (v : Table d p k q Q) (b : i ≤ p)
    (c : n ≤ p+3*d+1) :
    (state (A i) (Q i)).eval (n:ℚ)=(a (k+i+p*n)*q (k+i+p*n)^2:ℕ) := by
  rw [state,eval_mul,eval_pow,u.value i b n c,v.value i b n c,Nat.cast_mul,Nat.cast_pow]

lemma Table.back (u : Table d p k a A) (v : Table d p k q Q) :
    state (A p) (Q p) = taylor 1 (state (A 0) (Q 0)) := by
  apply identify (state_cost (u.low _) (v.low _))
    (by rw [natDegree_taylor];exact state_cost (u.low _) (v.low _))
  intro n e
  rw [u.state_eval v le_rfl (by omega),taylor_eval,←Nat.cast_succ,
    u.state_eval v (Nat.zero_le _) (by omega),Nat.mul_succ,show k+p+p*n=k+0+(p*n+p) by omega]

lemma Table.rule (u : Table d p k a A) (v : Table d p k q Q)
    (s : ∀ j < horizon k d p,a (j+1)*q (j+1)^2+1=(a j+1)*(q j^2+q j+1)) (b : i < p) :
    state (A (i+1)) (Q (i+1))+1=(A i+1)*phi (Q i) := by
  apply identify (natDegree_add_le_of_degree_le (state_cost (u.low _) (v.low _)) (by simp))
    (output_cost (u.low _) (v.low _))
  intro n e
  have h : k+i+p*n < horizon k d p :=
    Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_left b _) (Nat.mul_le_mul_left _ (by omega))
  rw [eval_add,eval_one,u.state_eval v b (by omega),eval_mul,eval_add,eval_one,phi,
    eval_add,eval_add,eval_pow,eval_one,u.value i b.le n (by omega),v.value i b.le n (by omega),
    show k+(i+1)+p*n=k+i+p*n+1 by omega]
  exact_mod_cast s _ h

#print axioms Table.state_eval
#print axioms Table.back
#print axioms Table.rule
end
end SigmaRecurrence
