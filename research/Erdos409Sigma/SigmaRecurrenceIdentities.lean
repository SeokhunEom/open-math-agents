import SigmaRecurrenceQuasiPolynomial

/-! Sampling sufficiently many consecutive integers certifies a polynomial identity of the degree needed for a whole transition. -/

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

lemma identify (t : F.natDegree ≤ 3*d) (w : G.natDegree ≤ 3*d)
    (h : ∀ n : ℕ,n ≤ 3*d → F.eval (n:ℚ) = G.eval (n:ℚ)) : F=G := by
  apply eq_of_natDegree_lt_card_of_eval_eq F G (f:=fun i : Fin (3*d+1) => (i.val:ℚ))
  · exact Nat.cast_injective.comp Fin.val_injective
  · exact fun i => h _ (Nat.le_of_lt_succ i.isLt)
  simpa using max_le t w

lemma state_cost (g : F.natDegree ≤ d) (w : G.natDegree ≤ d) :
    (state F G).natDegree ≤ 3*d := by
  unfold state
  apply natDegree_mul_le.trans
  rw [natDegree_pow]
  omega

lemma output_cost (g : F.natDegree ≤ d) (w : G.natDegree ≤ d) :
    ((F+1)*phi G).natDegree ≤ 3*d := by
  apply natDegree_mul_le.trans
  have t : (F+1).natDegree ≤ d := natDegree_add_le_of_degree_le g (by simp)
  have y : (phi G).natDegree ≤ 2*d := by
    apply natDegree_add_le_of_degree_le _ (by simp)
    exact natDegree_add_le_of_degree_le (by rw [natDegree_pow]; omega) (by omega)
  omega

#print axioms identify
#print axioms state_cost
#print axioms output_cost
end
end SigmaRecurrence
