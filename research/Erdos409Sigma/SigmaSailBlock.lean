import SigmaSailRestore

/-! Start each run at a triple, keeping at least a full radius of adjacent transitions. -/

namespace SigmaSail
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (step_formula)
open SigmaHeavy (Balanced Simple Rough Patch)
open SigmaTrio (Distinct Fourth)
open SigmaQuota (degree)
variable {a q r t y c n M H w i j k b d B L : ℕ} {x : ℕ → ℕ}

structure Run (M B H : ℕ) (x : ℕ → ℕ) (b : ℕ) : Prop where
  triple : Distinct M B (x b)
  height : 0< x b ∧ x b≤ M^7
  steps : ∀ j< H, Possible M (x (b+j)) (x (b+(j+1)))

lemma part (s : Chain x) (m : 256≤ M) (z : B^degree≤ M^(degree+1)) (h : 0< H)
    (v : SigmaTrio.Rich M B H x c) (w : c+(3*H+3)≤ n) (d : x n≤ M^7) :
    ∃ b,c≤ b ∧ b≤ c+(H+1) ∧ Run M B H x b := by
  obtain ⟨q,t,g⟩ := v.2 0 (by omega)
  rw [Nat.add_zero] at g
  have u (j : ℕ) (e : j≤ H) : Shape M B (x (c+q+j)) := by
    rw [add_assoc]
    exact v.1.1 _ (by omega)
  refine ⟨c+q,by omega,by omega,g,⟨by have := s.gt (c+q);omega,
    (s.inc.monotone (by omega)).trans d⟩,fun j e => ?_⟩
  rw [←add_assoc (c+q)]
  apply adjacent s m ((s.inc.monotone (by omega : c+q+j≤ n)).trans d) z (u _ e.le)
  rw [add_assoc (c+q)]
  exact u _ e

#print axioms Run
#print axioms part
end
end SigmaSail
