import SigmaTrioCharge

/-! Every block without nearby distinct triples contains a scarce fourth-power state. -/

namespace SigmaTrio
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}
open SigmaHeavy (Balanced Simple Rough Patch)
open SigmaQuarticMark (Step Start)
variable {q r y t c w : ℕ}

def Rich (M B H : ℕ) (x : ℕ → ℕ) (b : ℕ) :=
  Patch M B H x b ∧ ∀ j<2*H,∃ u≤ H+1, Distinct M B (x (b+j+u))

def Many (M B H : ℕ) (x : ℕ → ℕ) (b n : ℕ) :=
  ∃ c : ℕ,b≤ c ∧ c+2*M*(3*H+3)≤ n ∧
    M < 2*((range (2*M)).filter fun i => Rich M B H x (c+i*(3*H+3))).card

lemma missing (s : Chain x) (m : 3≤ M) (p : Patch M B H x b)
    (c : x (b+(3*H+1))≤ M^7) (y : B^d≤ M^(d+1)) (a : ¬Rich M B H x b) :
    ∃ u<3*H+3, Bad M d (x (b+u)) := by
  by_contra! g
  apply a
  refine ⟨p,fun j h => ?_⟩
  obtain ⟨i,t,z⟩ := p.2 j h.le
  have u : j+i+2≤3*H+1 := by omega
  obtain ⟨r,e⟩ := p.1 (j+i+1) (by omega)
  obtain ⟨v,f⟩ := p.1 (j+i+2) u
  rw [add_assoc b j i] at z
  rw [←add_assoc b _ 1] at r e
  rw [←add_assoc b _ 2] at v f
  have k := (s.inc.monotone (show b+(j+i)+2≤ b+(3*H+1) by omega)).trans c
  rcases charge s z m r e v f k y with q|q|q
  · exact ⟨i,by omega,by rw [add_assoc b];exact q⟩
  · exact ⟨i+1,by omega,by rw [←add_assoc,add_assoc b];exact q⟩
  exact (g _ (by omega : j+i<3*H+3) q).elim

lemma small_list (W : Finset (ℕ × ℕ)) (m : 2^(d+1)≤ M)
    (z : W.card^(d+1)≤ M^d) : 2*W.card≤ M := by
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) (Nat.zero_le _)
  rw [mul_pow,pow_succ' M]
  exact Nat.mul_le_mul m z

#print axioms missing
#print axioms small_list
end
end SigmaTrio
