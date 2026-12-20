import SigmaBeaconValuation

/-! A bounded logarithmic term at a unit prevents its corresponding factor from having small valuation. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}

lemma linear_safe (e : x+1≠0) (h : v (firstTerm x)≤1) : 1≤ v (x+1) := by
  rw [firstTerm,v.map_div,map_one] at h
  exact (div_le_one₀ (lt_of_le_of_ne zero_le (v.ne_zero_iff.mpr e).symm)).mp h

lemma quadratic_safe (g : v 3=1) (e : G x≠0) (u : v x=1) (h : v (rootTerm x)≤1) :
    1≤ v (G x) := by
  have f : v (1-(x-1)*rootTerm x)≤1 := by
    apply v.map_sub_le (map_one v).le
    rw [v.map_mul]
    exact (mul_le_of_le_one_left zero_le (v.map_sub_le u.le (map_one v).le)).trans h
  have t : (1-(x-1)*rootTerm x)*G x=3 := by
    rw [rootTerm,sub_mul,one_mul,mul_assoc,div_mul_cancel₀ _ e,G]
    ring
  have m := mul_le_of_le_one_left (zero_le (a:=v (G x))) f
  rw [←v.map_mul,t,g] at m
  exact m

lemma bounded_sum (k : x+y+z=0) : (v y≤1 → v z≤1 → v x≤1) ∧
    (v x≤1 → v z≤1 → v y≤1) ∧ (v x≤1 → v y≤1 → v z≤1) := by
  refine ⟨fun l m => ?_,fun l m => ?_,fun l m => ?_⟩
  · rw [show x=-(y+z) by linear_combination k,v.map_neg]
    exact v.map_add_le l m
  · rw [show y=-(x+z) by linear_combination k,v.map_neg]
    exact v.map_add_le l m
  rw [show z=-(x+y) by linear_combination k,v.map_neg]
  exact v.map_add_le l m

#print axioms linear_safe
#print axioms quadratic_safe
#print axioms bounded_sum
end
end SigmaBeacon
