import SigmaBeaconValuation

/-! The product equation forces the remaining ratio to be smaller than one. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}

def Two (x y z : Γ) := (1< x ∧ 1< y) ∨ (1< x ∧ 1< z) ∨ (1< y ∧ 1< z)

lemma ratio_product (a : p≠0) (b : q≠0) (c : r≠0)
    (f : source A Q R=source (p:ℂ) q r) :
    source (A/p) (Q/q) (R/r)=1 := by
  have n : source (p:ℂ) q r≠0 := by unfold source; positivity
  rw [source,div_mul_div_comm,div_pow,div_mul_div_comm]
  exact (div_eq_one_iff_eq n).mpr f

lemma remaining {X Y Z : Γ} (h : X*(Y*Z)^2=1) (u : Two X Y Z) :
    (1< X ∧ 1< Y ∧ Z<1) ∨ (1< X ∧ 1< Z ∧ Y<1) ∨ (1< Y ∧ 1< Z ∧ X<1) := by
  have l := h.not_gt
  rcases u with ⟨f,g⟩|⟨f,g⟩|⟨f,g⟩
  · left
    refine ⟨f,g,lt_of_not_ge fun k => l ?_⟩
    exact one_lt_mul_of_lt_of_le f (one_le_pow₀ (one_le_mul_of_one_le_of_one_le g.le k))
  · right; left
    refine ⟨f,g,lt_of_not_ge fun k => l ?_⟩
    exact one_lt_mul_of_lt_of_le f (one_le_pow₀ (one_le_mul_of_one_le_of_one_le k g.le))
  right; right
  refine ⟨f,g,lt_of_not_ge fun k => l ?_⟩
  exact one_lt_mul_of_le_of_lt k (one_lt_pow₀ (one_lt_mul_of_le_of_lt f.le g) (by decide))

lemma ratio_large (a : Nat.Prime p) (e : 1< v (x/p)) : v (p:ℂ)< v x := by
  have f : (p:ℂ)≠0 := by exact_mod_cast a.ne_zero
  rw [v.map_div] at e
  exact (one_lt_div₀ (lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr f).symm)).mp e

lemma ratio_small (a : Nat.Prime p) (e : v (x/p)<1) : v x<1 := by
  have f : (p:ℂ)≠0 := by exact_mod_cast a.ne_zero
  rw [v.map_div] at e
  exact ((div_lt_one₀ (lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr f).symm)).mp e).trans_le
    (nat_small v p)

#print axioms ratio_product
#print axioms remaining
#print axioms ratio_large
#print axioms ratio_small
end
end SigmaBeacon
