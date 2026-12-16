import SigmaCofactorDirect

/-! Small cofactor values on a nonlinear graph are sparse by reversing the two coordinates. -/

namespace SigmaCofactor
noncomputable section
open scoped Classical
open Filter Finset Polynomial
open SigmaTurning (Frame Run Record Scale total Cubic)
open SigmaRigidPaths (Matches Rigid Seen charts Nonlinear OnAny Three)
open SigmaAtlas (Bidegree Residues)
open SigmaSieve (Chain)
variable {N B i j k n : ℕ} {Z : ℕ → Frame} {q a : ℕ → ℕ}
variable {P : ℚ[X]} {L : Finset (ℕ → Frame)} {D : Finset (Polynomial (ℤ[X]))}

def pairs (B : ℕ) (P : ℚ[X]) :=
  (range (B^42+1) ×ˢ range (B^75+1)).filter fun z =>
    (P.natDegree=2 ∨ P.natDegree=3) ∧ P.eval (z.2:ℚ)=(z.1:ℚ)

lemma sparse (h : Scale B N) (P : ℚ[X]) : (pairs B P).card ≤ 2*B^23 := by
  by_cases s : (pairs B P).Nonempty
  · obtain ⟨z,u⟩ := s
    have d := (mem_filter.mp u).2.1
    apply h.estimate X P (by rw [natDegree_X];decide) (by omega) (by omega)
    · intro y e
      obtain ⟨v,w⟩ := mem_filter.mp e
      obtain ⟨a,q⟩ := mem_product.mp v
      refine ⟨⟨Nat.le_of_lt_succ (mem_range.mp a),Nat.le_of_lt_succ (mem_range.mp q)⟩,?_⟩
      exact eval_X.trans w.2.symm
    intro y _ R _ _ g
    have v := congrArg natDegree g
    rw [natDegree_X,natDegree_comp] at v
    rcases d with r|r <;> rw [r] at v <;> omega
  rw [not_nonempty_iff_eq_empty.mp s,card_empty]
  exact Nat.zero_le _

lemma size (h : Scale B N) (x : i^3≤N^5) : i≤B^42 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
  have t := h.pos
  rw [←pow_mul]
  refine x.trans ((Nat.pow_le_pow_left h.upper _).trans ?_)
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

#print axioms sparse
#print axioms size
end
end SigmaCofactor
