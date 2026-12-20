import SigmaBeaconValuation

/-! Off the unit sphere the two denominator factors are large, and the associated logarithmic terms are bounded. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}

lemma linear_large (h : 1< v x) : 1< v (x+1) := by
  rw [v.map_add_eq_of_lt_left ((map_one v).trans_lt h)]
  exact h

lemma quadratic_large (h : 1< v x) : v x< v (G x) := by
  have l : v x< v (x^2) := by
    rw [v.map_pow,sq]
    exact lt_mul_of_one_lt_right (zero_le.trans_lt h) h
  have k : v x<v (x^2+x) := by rwa [v.map_add_eq_of_lt_left l]
  rw [G,v.map_add_eq_of_lt_left ((map_one v).trans_lt (h.trans k))]
  exact k

lemma linear (h : v x≠1) : 1≤ v (x+1) ∧ v (firstTerm x)≤1 := by
  have k : 1≤ v (x+1) := by
    rcases lt_or_gt_of_ne h with m|m
    · rw [v.map_add_eq_of_lt_right (m.trans_eq (map_one v).symm),map_one]
    exact (linear_large v m).le
  refine ⟨k,?_⟩
  rw [firstTerm,v.map_div,map_one]
  exact (div_le_one₀ (zero_lt_one.trans_le k)).mpr k

lemma quadratic (h : v x≠1) : 1≤ v (G x) ∧ v (rootTerm x)≤1 := by
  have l : v (2:ℂ)≤1 := by simpa using nat_small v 2
  have k : 1≤ v (G x) ∧ v x≤ v (G x) := by
    rcases lt_or_gt_of_ne h with m|m
    · have e : v (x^2)<1 := by
        rw [v.map_pow]
        exact pow_lt_one₀ zero_le m (by decide)
      have f := (v.map_add _ _).trans_lt (max_lt e m)
      rw [G,v.map_add_eq_of_lt_right (f.trans_eq (map_one v).symm),map_one]
      exact ⟨le_rfl,m.le⟩
    have f := quadratic_large v m
    exact ⟨(m.trans f).le,f.le⟩
  refine ⟨k.1,?_⟩
  rw [rootTerm,v.map_div]
  exact (div_le_one₀ (zero_lt_one.trans_le k.1)).mpr (v.map_add_le k.2 (l.trans k.1))

#print axioms linear_large
#print axioms quadratic_large
#print axioms linear
#print axioms quadratic
end
end SigmaBeacon
