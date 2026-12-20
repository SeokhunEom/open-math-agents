import SigmaPeakDetect
import SigmaPeakDominant

/-! A cubic transition propagates integrality with the same precision. -/

namespace SigmaPeak
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}

def Accurate (p m : ℕ) (J : ℕ → I → ℚ) (B : ℚ) (E : Cube I → ℚ) :=
  ∀ c : ℚ,1<c → Box p E (B^3*c) → ∀ n ≤ 3*m,padicNorm p (form E (cube J n)) < c

theorem Precision.advance (v : Precision p m J B)
    (u : Test p m J o) (a₀ : Test p m J a) (q₀ : Test p m J q)
    (b₀ : padicNorm p (form b (J 0))=1) (r₀ : padicNorm p (form r (J 0))=1)
    (k₀ : Accurate p m J B (equation o a q b r)) :
    Test p m J b ∧ Test p m J r := by
  obtain ⟨j,h,f,s,d⟩ := v.first b₀
  obtain ⟨k,l,g,t,y⟩ := v.first r₀
  let c := padicNorm p (coeff J b j)
  let e := padicNorm p (coeff J r k)
  have a₁ : c*e*e ≤ 1 := by
    by_contra! w
    have z : j+k+k≤3*m := by omega
    have i := k₀ _ w (equation_bound v.pos s t (v.test u).1 (v.test a₀).1 (v.test q₀).1 d y) _ z
    exact i.ne (dominant (v.test u).2 (v.test a₀).2 (v.test q₀).2 z
      (tensor_peak f g s t h l) w)
  have m₁ : c*e≤1 := (le_mul_of_one_le_right
    (mul_nonneg (zero_le_one.trans s) (zero_le_one.trans t)) t).trans a₁
  have m₂ : c≤1 := (le_mul_of_one_le_right (zero_le_one.trans s) t).trans m₁
  have m₃ : e≤1 := (le_mul_of_one_le_left (zero_le_one.trans t) s).trans m₁
  exact ⟨fun i hi => (f.bound i (by omega)).trans m₂,fun i hi => (g.bound i (by omega)).trans m₃⟩

#print axioms Precision.advance
end
end SigmaPeak
