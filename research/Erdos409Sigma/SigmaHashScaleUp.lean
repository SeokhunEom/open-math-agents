import SigmaHashInverse

/-! Choose a fixed degree and sample size before the base grows. Two or more variables suffice. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
open SigmaHash SigmaPaint MvPolynomial
variable {H : Type} [Fintype H] {P : Finset ℕ} {E : ℕ}

def base (n : ℕ) := 16^n

lemma base_large (a : ℕ) : ∀ᶠ n : ℕ in atTop, a ≤ base n := by
  exact (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 16 by decide)).eventually
    (eventually_ge_atTop a)

lemma parameters (H : Type) [Fintype H] (dim : 2 ≤ Fintype.card H)
    (E : ℕ) (hC : 0 < C) (hK : 0 < K) :
    ∃ D t : ℕ, 0 < D ∧ 0 < t ∧ 16*C*K*(scale H E*D) ≤ t ∧
      scale H E*t < (D+1)^Fintype.card H := by
  let D := (16*C*K)*(scale H E)^2+1
  let t := 16*C*K*(scale H E*D)
  have a : 0 < D := Nat.succ_pos _
  have b : 0 < scale H E := by unfold scale; omega
  refine ⟨D,t,a,by unfold t; positivity,le_rfl,?_⟩
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (Nat.succ_pos D) dim)
  have e : scale H E*t+D = D^2 := by unfold t D; ring
  nlinarith

def GoodPrime (x : I → H → ℕ) (B m K : ℕ) : Prop :=
  ∃ p ∈ primes (B^m) (B^(m+1)), Fintype.card I ≤ 2*(good (residue p x) K p).card

theorem find_prime (H : Type) [Fintype H] (dim : 2 ≤ Fintype.card H)
    (E m K : ℕ) (hm : 0 < m) (hK : 0 < K) :
    ∃ D L, ∀ᶠ n : ℕ in atTop, ∀ {I : Type} [Fintype I] (x : I → H → ℕ),
      Function.Injective x → (∀ i j,x i j ≤ (base n)^E) →
      (base n)^(m+2) ≤ Fintype.card I → Sparse x D L → GoodPrime x (base n) m K := by
  let C := 64*(m+1)
  obtain ⟨D,t,hd,ht,z,v⟩ := parameters H dim E (show 0 < C by unfold C; positivity) hK
  refine ⟨D,16*C*K*E+1,?_⟩
  filter_upwards [supply m hm,base_large 2,base_large ((D+1)^Fintype.card H),
    base_large (2*K),base_large (4*C*(t*E))] with n w hb hc hk hs
  intro I inst x xi u hi s
  have b : 1 < base n := hb
  have : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by positivity) hi)
  refine inverse (C := C) x xi u b hd hc ?_ ?_ ?_ t ht z v hs s
  · intro p hp
    obtain ⟨l,a,_⟩ := mem.mp hp
    exact ⟨l,lt_of_le_of_lt (Nat.le_self_pow (by omega : m ≠ 0) _) a⟩
  · intro p hp
    refine (Nat.mul_le_mul hk (mem.mp hp).2.2).trans ?_
    rwa [mul_comm,←pow_succ]
  simpa only [C,base,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using w

#print axioms base_large
#print axioms parameters
#print axioms find_prime
end
end SigmaSieveHash
