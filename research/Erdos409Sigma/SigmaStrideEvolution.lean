import SigmaRepeatProgram

/-! Application of a matrix to the basis advances both evaluations by one stride. -/

namespace SigmaStride
noncomputable section
open Finset Module Polynomial
open scoped Classical
open SigmaRecurrence
open SigmaTranslatedPrime (state phi Large Cycle)
open SigmaProbes (form combine compose)
open SigmaForecast (Duo Vec readAt)
open SigmaRepeat (applyRows Pattern)
variable {d p m n k r i j h L B : ℕ} {I : Type}
variable {a q : ℕ → ℕ} {c : Fin (d+1) → ℚ}
variable {f : ℕ → Duo I} {C : I → Vec I} {z : Vec I}

variable [Fintype I]

def turn (C : I → Vec I) (z : Vec I) := fun j => form (C j) z

lemma advance (w : ∀ j ≤ m,f (j+h)=applyRows (f j) C) (z : Vec I)
    (e : i+n*h ≤ m) :
    form (f (i+n*h)).1 z=form (f i).1 ((turn C)^[n] z) ∧
    form (f (i+n*h)).2 z=form (f i).2 ((turn C)^[n] z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,←add_assoc] at e ⊢
    rw [w _ (by omega),Function.iterate_succ_apply]
    simp only [applyRows,SigmaProbes.compose]
    exact ih (turn C z) (by omega)

lemma form_sum (x : Vec I) (v : ℕ → Vec I)
    (p : v (d+1)=∑ j,c j • v j.val) :
    form x (v (d+1))=∑ j,c j * form x (v j.val) := by
  rw [p]
  simp only [form,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

#print axioms advance
#print axioms form_sum
end
end SigmaStride
