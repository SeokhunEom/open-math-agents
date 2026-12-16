import SigmaPowerOrbit

/-! A small decrease in level converts a fixed fraction bound into a power saving. -/

namespace SigmaPowerStarts
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaPairTarget (unique_pair)
open SigmaPowerFamily (Family Bound)
variable {d m N X T b k i j L : ℕ} {a q r c : ℕ → ℕ}
variable {Q A : ℕ → ℕ → ℕ} {S : Finset ℕ}

lemma lower (p : 0<d) (x : X^(10*d)≤N^(3*(10*d)+1))
    (e : N^(10*d)< m^(10*d+1)) : X^(2*d)≤ m^(3*(2*d)+1) := by
  have u : 0< m := Nat.pos_of_ne_zero (by intro t;simp [t] at e)
  apply (Nat.pow_le_pow_iff_left (show 5*(10*d)≠0 by positivity)).mp
  rw [←pow_mul,←pow_mul,show 2*d*(5*(10*d))=10*d*(10*d) by ring,pow_mul]
  apply (Nat.pow_le_pow_left x _).trans
  rw [←pow_mul,mul_comm,pow_mul]
  apply (Nat.pow_le_pow_left e.le _).trans
  rw [←pow_mul]
  apply Nat.pow_le_pow_right u
  nlinarith

theorem rescale (p : 0<d) (T : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ m b : ℕ,T≤ m ∧ 0< m ∧ m≤N ∧ 0<b ∧ b^d≤ m ∧
    (∀ X : ℕ,X^(10*d)≤N^(3*(10*d)+1) → X≤b*m^3) ∧
    (∀ k : ℕ,k< m → k^(10*d+1)≤N^(10*d)) := by
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop ((max T (2^(2*d)))^(10*d+1))]
    with N h u
  have f : ∃ m : ℕ,N^(10*d)< m^(10*d+1) :=
    ⟨N,Nat.pow_lt_pow_right h (by omega)⟩
  let m := Nat.find f
  have z : N^(10*d)< m^(10*d+1) := Nat.find_spec f
  have b : max T (2^(2*d))< m := by
    apply lt_of_not_ge
    intro i
    exact z.not_ge ((Nat.pow_le_pow_left i _).trans
      (u.trans (Nat.le_self_pow (by positivity) _)))
  obtain ⟨v,g,a,s⟩ := SigmaPowerGrowth.box p (le_trans (le_max_right ..) b.le)
  refine ⟨m,v,(le_max_left ..).trans b.le,by omega,
    Nat.find_min' f (Nat.pow_lt_pow_right h (by omega)),g,a,
    fun X x => s _ (lower p x z),?_⟩
  exact fun k hk => le_of_not_gt (Nat.find_min f hk)

#print axioms lower
#print axioms rescale
end
end SigmaPowerStarts
