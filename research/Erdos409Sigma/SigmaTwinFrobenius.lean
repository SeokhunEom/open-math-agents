import SigmaTwinSquare

/-! Iterate Frobenius to remove every prior bound on nilpotence. -/

namespace SigmaTwin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R S : Type} [CommRing R] [CommRing S]
variable {L M U m n w x y : R}

lemma descend [CharP R 2] (p : Step L M 1 w x) (q : Step M U 1 x y)
    (k : ℕ) (a : w^(2^k)=0) (b : x^(2^k)=0) (c : y^(2^k)=0) :
    L=0 ∧ M=0 ∧ U=0 ∧ w=0 ∧ x=0 ∧ y^2=0 := by
  have e : (2:R)=0 := by simpa using CharP.cast_eq_zero R 2
  induction k generalizing L M U w x y with
  | zero =>
    simp only [pow_zero,pow_one] at a b c
    subst w x y
    exact square_step e p q (by norm_num) (by norm_num) (by norm_num)
  | succ k ih =>
    have f := p.map (frobenius R 2)
    have g := q.map (frobenius R 2)
    simp only [map_one,frobenius_def] at f g
    rw [pow_succ',pow_mul] at a b c
    obtain ⟨_,_,_,r,s,t⟩ := ih f g a b c
    exact square_step e p q r s (by rw [←pow_mul] at t;exact t)

theorem collapse (e : (2:R)=0) (p : Step L M 1 w x) (q : Step M U 1 x y)
    (a : IsNilpotent w) (b : IsNilpotent x) (c : IsNilpotent y) :
    L=0 ∧ M=0 ∧ U=0 ∧ w=0 ∧ x=0 ∧ y^2=0 := by
  nontriviality R
  let : CharP R 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using e)
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  obtain ⟨k,hk⟩ := c
  have l := Nat.lt_two_pow_self (n:=i+j+k)
  apply descend p q (i+j+k)
  · exact pow_eq_zero_of_le (by omega : i ≤ _) hi
  · exact pow_eq_zero_of_le (by omega : j ≤ _) hj
  exact pow_eq_zero_of_le (by omega : k ≤ _) hk

#print axioms descend
#print axioms collapse
end
end SigmaTwin
