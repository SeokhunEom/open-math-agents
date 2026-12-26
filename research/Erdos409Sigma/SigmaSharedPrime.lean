import Mathlib

/-! A lower bound on the complementary factor when the same prime power
recurs in successive divisor-sum iterates. -/

namespace SigmaJade
noncomputable section
open Finset

variable {q k m s y g : ℕ}

lemma inverse_block_bound (p : 2 ≤ q) (h : q^2 ≤ g) (u : ℕ) :
    (q+1) * ((q-1) * ∑ j ∈ range (u+1), g^j) < q^2*g^u := by
  have i : (q+1)*(q-1)+1 = q^2 := by
    calc (q+1)*(q-1)+1 = ((q-1)+1)^2 := by
           have r : q+1 = (q-1)+2 := by omega
           rw [r]; ring
         _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
  induction u with
  | zero =>
    simp only [Nat.zero_add, range_one, sum_singleton, pow_zero, mul_one]
    omega
  | succ u ih =>
    have a : q^2*g^u ≤ g^(u+1) := by
      rw [pow_succ' g]
      exact Nat.mul_le_mul_right _ h
    have w : (q+1)*((q-1)*g^(u+1)) + g^(u+1) = q^2*g^(u+1) := by
      calc _ = ((q+1)*(q-1)+1)*g^(u+1) := by ring
           _ = _ := by rw [i]
    rw [sum_range_succ, mul_add, mul_add, add_comm, ← w]
    exact Nat.add_lt_add_left (ih.trans_le a) _

lemma inverse_block_dvd (p : 2 ≤ q)
    (e : y+1 = (∑ j ∈ range (k+1), q^j)*s) (d : q^m ∣ y) {u : ℕ}
    (z : m ≤ (k+1)*u) :
    q^m ∣ s + (q-1)*(∑ j ∈ range u, (q^(k+1))^j) := by
  let A := ∑ j ∈ range (k+1), q^j
  let B := ∑ j ∈ range u, (q^(k+1))^j
  have f : A*(q-1)+1 = q^(k+1) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ q)] using geom_sum_mul_add (q-1) (k+1)
  have r : 1 ≤ q^(k+1) := pow_pos (by omega : 0 < q) _
  have b : B*(q^(k+1)-1)+1 = (q^(k+1))^u := by
    simpa only [Nat.sub_add_cancel r] using geom_sum_mul_add (q^(k+1)-1) u
  have j : A*((q-1)*B)+1 = q^((k+1)*u) := by
    have i : q^(k+1)-1 = A*(q-1) := by rw [← f, Nat.add_sub_cancel]
    rw [pow_mul, ← b, i]
    ring
  have o : s + (q-1)*B + (q-1)*B*y = q^((k+1)*u)*s := by
    calc _ = s + (q-1)*B*(y+1) := by ring
         _ = _ := by rw [e, ← j]; dsimp only [A]; ring
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right d ((q-1)*B))).mpr
  rw [o]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ z) _

theorem sharp (p : 2 ≤ q) (l : 0 < k)
    (e : y+1 = (∑ j ∈ range (k+1), q^j)*s) (d : q^m ∣ y) : q^m < (q+1)*s := by
  have a : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at e)
  cases m with
  | zero =>
    rw [pow_zero]
    exact (by omega : 1 < q+1).trans_le (Nat.le_mul_of_pos_right _ a)
  | succ m =>
    let u := m / (k+1)
    let g := q^(k+1)
    let D := (q-1)*(∑ j ∈ range (u+1), g^j)
    have t : m+1 ≤ (k+1)*(u+1) := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp (Nat.lt_succ_self _)
    have b : q^(m+1) ≤ s + D :=
      Nat.le_of_dvd (Nat.add_pos_left a _) (inverse_block_dvd p e d t)
    have f : g^u ≤ q^m := by
      rw [show g^u = q^((k+1)*u) from (pow_mul _ _ _).symm]
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_div_le _ _)
    have v : (q+1)*D < q*q^(m+1) := by
      have z : q^2 ≤ g := Nat.pow_le_pow_right (by omega) (by omega)
      apply (inverse_block_bound p z u).trans_le
      exact (Nat.mul_le_mul_left (q^2) f).trans_eq (by rw [pow_succ]; ring)
    have b' := Nat.mul_le_mul_left (q+1) b
    rw [add_mul, one_mul, mul_add] at b'
    omega

theorem lower (p : q.Prime) (l : 0 < k)
    (e : y+1 = (∑ j ∈ range (k+1), q^j)*s) (d : q^m ∣ y) : q^m ≤ q^2*s :=
  (sharp p.two_le l e d).le.trans (Nat.mul_le_mul_right _ (by nlinarith [p.two_le]))

#print axioms inverse_block_bound
#print axioms inverse_block_dvd
#print axioms sharp
#print axioms lower

end
end SigmaJade

/-! The exact residue loss is one power of q. The exponent is the
distance from m to the next multiple of k+1. -/

namespace SigmaJade
noncomputable section
open Finset

variable {q k m s y u : ℕ}

lemma residue_bound (p : 2 ≤ q)
    (e : y+1 = (∑ j ∈ range (k+1), q^j)*s) (d : q^m ∣ y)
    (z : m ≤ (k+1)*u) :
    (∑ j ∈ range (k+1), q^j)*q^m ≤ y + q^((k+1)*u) := by
  let A := ∑ j ∈ range (k+1), q^j
  let B := ∑ j ∈ range u, (q^(k+1))^j
  have o : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at e)
  have b : q^m ≤ s + (q-1)*B :=
    Nat.le_of_dvd (Nat.add_pos_left o _) (inverse_block_dvd p e d z)
  have f : A*(q-1)+1 = q^(k+1) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ q)] using geom_sum_mul_add (q-1) (k+1)
  have r : 1 ≤ q^(k+1) := pow_pos (by omega : 0 < q) _
  have h : B*(q^(k+1)-1)+1 = (q^(k+1))^u := by
    simpa only [Nat.sub_add_cancel r] using geom_sum_mul_add (q^(k+1)-1) u
  have i : q^(k+1)-1 = A*(q-1) := by rw [← f, Nat.add_sub_cancel]
  apply (Nat.mul_le_mul_left A b).trans_eq
  change y+1 = A*s at e
  rw [pow_mul, ← h, i, mul_add, ← e]
  ring

lemma quotient (p : 2 ≤ q)
    (e : y+1 = (∑ j ∈ range (k+1), q^j)*s) (d : q^m ∣ y) :
    q^m*(∑ j ∈ range k, q^j) ≤ y := by
  obtain ⟨a, b, c⟩ : ∃ a : ℕ, m ≤ (k+1)*a ∧ (k+1)*a ≤ m+k := by
    cases m with
    | zero => exact ⟨0, by simp⟩
    | succ n =>
      refine ⟨n/(k+1)+1, ?_, ?_⟩
      · rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp (Nat.lt_succ_self _)
      rw [Nat.mul_succ]
      have h := Nat.mul_div_le n (k+1)
      omega
  have t := (residue_bound p e d b).trans
    (Nat.add_le_add_left (Nat.pow_le_pow_right (by omega : 0 < q) c) y)
  rw [sum_range_succ, add_mul, pow_add, mul_comm _ (q^m), mul_comm (q^k)] at t
  exact Nat.le_of_add_le_add_right t

lemma combined (p : 2 ≤ q) (l : 0 < k)
    (e : y+1 = (∑ j ∈ range (k+1), q^j)*s) (d : q^m ∣ y) :
    q^(k+m) ≤ q*y := by
  have t := Nat.mul_le_mul_left q (quotient p e d)
  have a : q^k ≤ q * ∑ j ∈ range k, q^j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
    rw [pow_succ', sum_range_succ]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  exact (pow_add q k m).le.trans ((Nat.mul_le_mul_right (q^m) a).trans
    ((le_of_eq (by ring : q * (∑ j ∈ range k, q^j) * q^m =
      q * (q^m * ∑ j ∈ range k, q^j))).trans t))

lemma near (p : 2 ≤ q)
    (e : y+1 = (∑ j ∈ range (k+1), q^j)*s) (d : q^m ∣ y) (z : m ≤ k+1) :
    q^m ≤ s + (q-1) := by
  have v := inverse_block_dvd p e d (u:=1) (by simpa using z)
  have a : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at e)
  exact Nat.le_of_dvd (Nat.add_pos_left a _) (by simpa using v)

#print axioms residue_bound
#print axioms quotient
#print axioms combined
#print axioms near

end
end SigmaJade

/-! A bound for two consecutive terms at one prime. Neither exponent need be maximal. -/

namespace SigmaJade
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma Nat
variable {q k x y m c : ℕ}

theorem primary (p : q.Prime) (l : 0<x) (a : q^k ∣ x)
    (o : 0<y) (e : y+1=σ 1 x) (t : q^m ∣ y) : q^k*q^m ≤ q*y := by
  have i := (p.pow_dvd_iff_le_factorization l.ne').mp a
  by_cases j : 0<x.factorization q
  · have v := p.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl p l.ne')
    have b : y+1=(∑ j ∈ range (x.factorization q+1),q^j)*σ 1 (ordCompl[q] x) := by
      rw [e,←sigma_one_apply_prime_pow p,
        ←isMultiplicative_sigma.map_mul_of_coprime (v.pow_left _),
        Nat.ordProj_mul_ordCompl_eq_self]
    rw [←pow_add]
    exact (Nat.pow_le_pow_right p.pos (Nat.add_le_add_right i _)).trans
      (SigmaJade.combined p.two_le j b t)
  have u : k=0 := by omega
  rw [u,pow_zero,one_mul]
  exact (Nat.le_of_dvd o t).trans (Nat.le_mul_of_pos_left _ p.pos)

lemma primary_product {a v : ℕ} (p : q.Prime) (l : 0<x) (j : a=q^k*c) (a₀ : a∣x)
    (o : 0<y) (e : y+1=σ 1 x) (t : v∣y) :
    a*v ≤ (q*c*ordCompl[q] v)*(y+1) := by
  have d : q^k ∣ x := dvd_trans ⟨c,j⟩ a₀
  have m := primary p l d o e ((Nat.ordProj_dvd v q).trans t)
  calc
    _ = (q^k * ordProj[q] v)*(c*ordCompl[q] v) := by
      rw [j,show q^k*c*v=q^k*(ordProj[q] v*ordCompl[q] v)*c by
        rw [Nat.ordProj_mul_ordCompl_eq_self];ring];ring
    _ ≤ q*y*(c*ordCompl[q] v) := Nat.mul_le_mul_right _ m
    _ = (q*c*ordCompl[q] v)*y := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

#print axioms primary
#print axioms primary_product

end
end SigmaJade
