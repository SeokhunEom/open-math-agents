import SigmaBeaconWeights
import SigmaBeaconFactors
import SigmaBeaconRescue

/-! If at most one coordinate has valuation one, the critical point cannot have any coordinate larger than one. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}

def Sparse (x y z : Γ) :=
  (x≠1 ∧ y≠1) ∨ (x≠1 ∧ z≠1) ∨ (y≠1 ∧ z≠1)

def Admissible (s : ℚ) (x y z : ℂ) :=
  Sparse (v x) (v y) (v z) ∧ (Units v s ∨ v x≠1 ∧ v y≠1 ∧ v z≠1)

lemma factors (b : (A+1)*G Q*G R=1)
    (w : (-2*(1+(s:ℂ)))*firstTerm A+1*rootTerm Q+(s:ℂ)*rootTerm R=0)
    (h : Admissible v s A Q R) : 1≤ v (A+1) ∧ 1≤ v (G Q) ∧ 1≤ v (G R) := by
  obtain ⟨u,⟨j,k,l⟩|⟨j,k,l⟩⟩ := h
  · have f := bounded_sum v w
    simp only [one_mul,map_mul,k,l] at f
    have m := left_ne_zero_of_mul_eq_one b
    have d := linear_safe v (left_ne_zero_of_mul m)
    have e := quadratic_safe v j (right_ne_zero_of_mul m)
    have g := quadratic_safe v j (right_ne_zero_of_mul_eq_one b)
    refine ⟨?_,?_,?_⟩
    · by_cases a : v A=1
      · obtain ⟨t,r⟩ : v Q≠1 ∧ v R≠1 := by unfold Sparse at u; tauto
        exact d (f.1 (quadratic v t).2 (quadratic v r).2)
      exact (linear v a).1
    · by_cases q : v Q=1
      · obtain ⟨t,r⟩ : v A≠1 ∧ v R≠1 := by unfold Sparse at u; tauto
        exact e q (f.2.1 (linear v t).2 (quadratic v r).2)
      exact (quadratic v q).1
    by_cases r : v R=1
    · obtain ⟨t,q⟩ : v A≠1 ∧ v Q≠1 := by unfold Sparse at u; tauto
      exact g r (f.2.2 (linear v t).2 (quadratic v q).2)
    exact (quadratic v r).1
  exact ⟨(linear v j).1,(quadratic v k).1,(quadratic v l).1⟩

#print axioms factors
end
end SigmaBeacon
