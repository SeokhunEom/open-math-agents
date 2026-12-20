import SigmaHeavyResidues

/-! At the fifth power scale the repeated part has two prime factors, with multiplicity allowed. -/

namespace SigmaHeavy
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}

def Balanced (M B n : ℕ) : Prop :=
  ∃ a q r : ℕ,a.Prime ∧ q.Prime ∧ r.Prime ∧ a≠q ∧ a≠r ∧
    a%12=1 ∧ q%3=2 ∧ r%3=2 ∧ M< a ∧ a< B ∧ M< q ∧ q< B ∧ M< r ∧ r< B ∧ n=a*(q*r)^2

lemma balanced (s : Chain x) (h : Deep M (x i)) (t : Rough M (x (i+1))) (m : 3≤ M)
    (c : x i≤ M^7) (y : x i≤ B*M^4) : Balanced M B (x i) := by
  obtain ⟨a,u,v,p,q,r,e,f,g,j,z⟩ := h.five (by omega) c
  have nt : ¬3∣x (i+1) := fun w => m.not_gt (t 3 (by decide) w)
  have y₁ : x i=a*(v*u)^2 := by rw [mul_comm v u,z]
  have l : a≠u := by rintro rfl;exact diagonal s p r e z
  have b : a≠v := by rintro rfl;exact diagonal s p q e y₁
  have d := residue s (m.trans_lt g) p q r e z (.inr nt)
  have w := residue s (m.trans_lt j) p r q e y₁ (.inr nt)
  obtain ⟨c₁,c₂,c₃⟩ := width (by omega : 0< M) f g j z
  exact ⟨a,u,v,p,q,r,l,b,e,d,w,f,lt_of_mul_lt_mul_right (c₁.trans_le y) (Nat.zero_le _),
    g,lt_of_mul_lt_mul_right (c₂.trans_le y) (Nat.zero_le _),
    j,lt_of_mul_lt_mul_right (c₃.trans_le y) (Nat.zero_le _),z⟩

lemma classify (s : Chain x) (m : 3≤ M) (h : Rough M (x i)) (t : Rough M (x (i+1)))
    (c : x i≤ M^7) (y : x i≤ B*M^4) : Simple (x i) ∨ Balanced M B (x i) :=
  (shape s i m h t).imp_right fun z => balanced s z t m c y

#print axioms balanced
#print axioms classify
end
end SigmaHeavy
