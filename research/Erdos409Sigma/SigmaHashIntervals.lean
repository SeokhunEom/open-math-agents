import SigmaHashCRT

/-! Products of primes from consecutive disjoint intervals are squarefree and have nearly matching lower and upper exponents. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
open SigmaHash SigmaPaint MvPolynomial
variable {H : Type} [Fintype H] {P : Finset ℕ} {E : ℕ}

def width : ℕ → ℕ
  | 0 => 0
  | r+1 => width r + (r+1)

structure Range (B r Q : ℕ) : Prop where
  sq : Squarefree Q
  lower : B^width r ≤ Q
  upper : Q ≤ B^(width r+r)
  factors : ∀ q : ℕ,q.Prime → q ∣ Q → B < q ∧ q ≤ B^(r+1)

lemma unit_range (B : ℕ) : Range B 0 1 := by
  refine ⟨squarefree_one,by simp [width],by simp [width],?_⟩
  exact fun q h v => (h.not_dvd_one v).elim

lemma extend {r Q : ℕ} (h : 1 < B) (q : Range B r Q)
    (v : p ∈ primes (B^(r+1)) (B^(r+2))) :
    Q.Coprime p ∧ Range B (r+1) (Q*p) := by
  obtain ⟨hp,l,u⟩ := mem.mp v
  have c : Q.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun t => l.not_ge (q.factors _ hp t).2)).symm
  refine ⟨c,Nat.squarefree_mul_iff.mpr ⟨c,q.sq,hp.squarefree⟩,?_,?_,?_⟩
  · rw [width,pow_add]
    exact Nat.mul_le_mul q.lower l.le
  · refine (Nat.mul_le_mul q.upper u).trans ?_
    rw [←pow_add,width]
    exact Nat.pow_le_pow_right h.le (by omega)
  intro a ha t
  rcases ha.dvd_mul.mp t with s|s
  · have z := q.factors _ ha s
    exact ⟨z.1,z.2.trans (Nat.pow_le_pow_right h.le (by omega))⟩
  have e : a = p := (Nat.prime_dvd_prime_iff_eq ha hp).mp s
  rw [e]
  exact ⟨lt_of_le_of_lt (Nat.le_self_pow (by omega : r+1 ≠ 0) _) l,u⟩

def need (r : ℕ) := width r+2*r+2

lemma remainder {r Q L : ℕ} (b : 8 ≤ B) (q : Range B r Q)
    (s : B^need (r+1) ≤ M) (t : M ≤ 8^r*Q*L) : B^((r+1)+3) ≤ L := by
  have e : 8^r*Q ≤ B^(width r+2*r) := by
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left b r) q.upper).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B^(width r+2*r) by positivity)
  refine le_trans ?_ (s.trans (t.trans (Nat.mul_le_mul_right L e)))
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by omega)
  rw [need,width]
  omega

#print axioms unit_range
#print axioms extend
#print axioms remainder
end
end SigmaSieveHash
