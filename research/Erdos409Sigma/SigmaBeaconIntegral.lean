import SigmaBeaconValuation

/-! A common positive power makes simultaneous expansion impossible at every valuation, forcing integrality. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}

def Same (x y : ℂ) := ∃ i j : ℕ, 0< i ∧ 0< j ∧ x^i=y^j

lemma Same.expands (h : Same x y) (g : 1< v x) : 1< v y := by
  obtain ⟨i,j,l,_,b⟩ := h
  have a := one_lt_pow₀ g l.ne'
  rw [←v.map_pow,b,v.map_pow] at a
  exact lt_of_not_ge fun k => a.not_ge (pow_le_one₀ zero_le k)

lemma integral (g : Same x y)
    (e : ∀ V : ValuationSubring ℂ, ¬(1< V.valuation x ∧ 1< V.valuation y)) :
    IsIntegral ℤ x := by
  by_contra h
  let T : Subring ℂ := (integralClosure ℤ ℂ).toSubring
  have m : x∉T := fun hx => h ((mem_integralClosure_iff ℤ ℂ).mp hx)
  let : IsIntegrallyClosedIn T ℂ :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure ℤ ℂ) ℂ)
  obtain ⟨V,_,l⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn m
  have n := lt_of_not_ge (mt (V.valuation_le_one_iff x).mp l)
  exact e V ⟨n,Same.expands V.valuation g n⟩

#print axioms Same.expands
#print axioms integral
end
end SigmaBeacon
