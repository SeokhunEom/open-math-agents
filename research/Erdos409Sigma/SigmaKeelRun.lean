import SigmaKeelTriple

/-! A length h trace with three starting primes has stationary leading coefficient only in degree five. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

theorem run (w₀ : Trace w I a Y 5 m y) (g : Segment L m Y) (e : SigmaTrio.Distinct M B₀ (Y 0))
    (d : 0< I.natDegree) (v : h≤ m+1) :
    Gain L (5*h) I (path w I h) (0< h → 5≤ I.natDegree) := by
  induction h with
  | zero => exact Gain.self (ne_zero_of_natDegree_gt d) (by omega)
  | succ h ih =>
    have t := ih (by omega)
    obtain ⟨A,Q,R,b,_,p,q⟩ := w₀.factor h (by omega)
    have f : eval (a:ℤ) (input A Q R)=(Y h:ℤ) := by
      rw [p];exact (w₀.state h (by omega)).value
    have z : 0<(input A Q R).natDegree := by rw [p,t.degree];exact d
    obtain ⟨s,r,j⟩ := factors (g h (by omega)).1 f b
    have l := step_gain s r j z
    rw [q,p] at l
    rw [Nat.mul_succ]
    refine (t.trans l).weaken le_rfl ?_
    rintro ⟨i,o⟩ _
    by_cases h₀ : h=0
    · subst h
      have k := five (three e f b) o
      rw [p,path_zero] at k
      exact k
    exact i (Nat.pos_of_ne_zero h₀)

#print axioms run
end
end SigmaKeel
