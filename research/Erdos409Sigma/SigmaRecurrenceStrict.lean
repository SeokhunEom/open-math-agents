import SigmaRecurrenceTable

/-! Positive large prime samples and the phase identities already force the initial state polynomial to be nonconstant. -/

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

lemma active {p : ℕ} (t : 0 < p)
    (h : ∀ i < p,Large p (A i) ∧ Large p (Q i))
    (s : ∀ i < p,state (A (i+1)) (Q (i+1))+1=(A i+1)*phi (Q i))
    (w : state (A p) (Q p)=taylor 1 (state (A 0) (Q 0))) :
    0 < (state (A 0) (Q 0)).natDegree := by
  let x i := (state (A i) (Q i)).eval 0
  have e (i : ℕ) (b : i < p) : x i < x (i+1) := by
    have z := congrArg (fun g : ℚ[X] => g.eval 0) (s i b)
    change (state _ _+1).eval 0=(_*phi _).eval 0 at z
    rw [eval_add,eval_one,eval_mul,eval_add,eval_one,phi,eval_add,eval_add,eval_one,eval_pow] at z
    have a := (h i b).1.positive
    have q := (h i b).2.positive
    change (state _ _).eval 0 < (state _ _).eval 0
    conv_lhs => rw [state,eval_mul,eval_pow]
    nlinarith [mul_pos (zero_lt_one.trans a) (zero_lt_one.trans q)]
  have m : ∀ i,0 < i → i ≤ p → x 0 < x i := by
    intro i b
    induction i with
    | zero => omega
    | succ i ih =>
      intro k
      by_cases v : i=0
      · subst i;exact e _ k
      exact (ih (by omega) (by omega)).trans (e i k)
  have z := m p t le_rfl
  by_contra! g
  obtain ⟨b,k⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero g)
  unfold x at z
  rw [w,←k,taylor_eval,eval_C,eval_C] at z
  exact lt_irrefl _ z

#print axioms active
end
end SigmaRecurrence
