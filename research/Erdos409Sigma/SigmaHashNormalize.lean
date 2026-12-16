import SigmaHashExponent

/-! Translate the selected congruence back to the original scale, retaining a polynomial number of points and control of every prime factor. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
open SigmaHash SigmaPaint MvPolynomial
variable {H : Type} [Fintype H] {P : Finset ℕ} {E : ℕ}

def Hashed (x : I → H → ℕ) (h : H) (N a K d k : ℕ) : Prop :=
  ∃ (Q : ℕ) (J : Type) (_ : Fintype J) (g : J ↪ I),
    1 < Q ∧ Squarefree Q ∧ Q ≤ N ∧ N^a ≤ Q^(a+1) ∧
    (∀ p : ℕ,p.Prime → p ∣ Q → N ≤ p^(K+2) ∧ p^a ≤ N) ∧
    Fintype.card I ≤ 8^K*Q*Fintype.card J ∧ N ≤ (Fintype.card J)^(K+2) ∧
    Sparse (x ∘ g) d k ∧ Eqn Q h (x ∘ g)

lemma normalize {x : I → H → ℕ} {h : H} {N a r d : ℕ} (b : 8 ≤ B)
    (j : 0 < r) (w : (need r+2)*a ≤ width r*(a+1))
    (y : (r+1)*a ≤ need r) (l : B^(need r+1) ≤ N)
    (u : N ≤ B^(need r+2)) (m : B^need r ≤ Fintype.card I)
    (s : Selection x h B r d k) : Hashed x h N a (need r) d k := by
  obtain ⟨Q,J,inst,g,q,t,z,v⟩ := s
  have e : 0 < width r := by nlinarith [triangular r]
  have b1 : 0 < B := by omega
  have o : 1 < Q := lt_of_lt_of_le (one_lt_pow₀ (by omega) e.ne') q.lower
  have f : B^2 ≤ Fintype.card J := by
    have c : 8^r*Q ≤ B^(width r+2*r) := by
      refine (Nat.mul_le_mul (Nat.pow_le_pow_left b r) q.upper).trans ?_
      rw [←pow_add]
      exact Nat.pow_le_pow_right b1 (by omega)
    apply Nat.le_of_mul_le_mul_left _ (pow_pos b1 (width r+2*r))
    rw [←pow_add]
    exact m.trans (t.trans (Nat.mul_le_mul_right _ c))
  refine ⟨Q,J,inst,g,o,q.sq,?_,?_,?_,?_,?_,z,v.resolve_left o.ne'⟩
  · exact q.upper.trans ((Nat.pow_le_pow_right b1 (by unfold need; omega)).trans l)
  · refine (Nat.pow_le_pow_left u a).trans ?_
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right b1 w).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left q.lower _)
  · intro p hp hpq
    have g0 := q.factors _ hp hpq
    refine ⟨u.trans (Nat.pow_le_pow_left g0.1.le _), (Nat.pow_le_pow_left g0.2 a).trans ?_⟩
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right b1 (y.trans (Nat.le_succ _))).trans l
  · have e0 : r ≤ need r := by unfold need; omega
    exact t.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) e0)))
  exact u.trans (Nat.pow_le_pow_left ((Nat.le_self_pow (by decide : 2 ≠ 0) B).trans f) _)

#print axioms normalize
end
end SigmaSieveHash
