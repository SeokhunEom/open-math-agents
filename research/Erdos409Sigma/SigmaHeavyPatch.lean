import SigmaHeavyBlocks

/-! Every interval of H transitions in a long quiet block contains a balanced product of five primes. -/

namespace SigmaHeavy
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}

def Patch (M B H : ℕ) (x : ℕ → ℕ) (b : ℕ) : Prop :=
  (∀ i≤3*H+1,Rough M (x (b+i)) ∧ (Simple (x (b+i)) ∨ Balanced M B (x (b+i)))) ∧
  (∀ j≤2*H,∃ i≤ H,Balanced M B (x (b+j+i)))

lemma subquiet (s : Chain x) (e : i+j≤ L) (r : M*(x (b+L)-x b)< x b) :
    M*(x (b+i+j)-x (b+i)) < x (b+i) := by
  have a := s.inc.monotone (Nat.le_add_right b i)
  have v := s.inc.monotone (show b+i+j≤ b+L by omega)
  exact (Nat.mul_le_mul_left _ (tsub_le_tsub v a)).trans_lt (r.trans_le a)

theorem patch (d : ℕ) (e : 0< d) :
    ∃ T : ℕ,∀ H≥ T,∀ M≥3,∀ B : ℕ,H^d≤ M^7 → H^d≤ B*M^4 →
      ∀ x : ℕ → ℕ,Chain x → ∀ b : ℕ,x (b+(3*H+3))≤ H^d →
      M*(x (b+(3*H+3))-x b)< x b → Patch M B H x b := by
  obtain ⟨T,t⟩ := interval d e
  refine ⟨T,fun H h M m B a y x s b p z => ?_⟩
  have g (j : ℕ) (f : j≤ b+(3*H+3)) := (s.inc.monotone f).trans p
  have v (j : ℕ) (f : j≤3*H+1) : Rough M (x (b+j+1)) := by
    rw [add_assoc]
    exact rough s (by omega) z
  constructor
  · intro i b₀
    have w := rough s (show i<3*H+3 by omega) z
    have c := g (b+i) (by omega)
    exact ⟨w,classify s m w (v _ b₀) (c.trans a) (c.trans y)⟩
  intro j r
  obtain ⟨i,f,k⟩ := t H h M m x s (b+j) (g _ (by omega))
    (subquiet s (by omega) z)
  have c := g (b+j+i) (by omega)
  refine ⟨i,f,balanced s k ?_ m (c.trans a) (c.trans y)⟩
  rw [add_assoc b j i]
  exact v _ (by omega)

#print axioms subquiet
#print axioms patch
end
end SigmaHeavy
