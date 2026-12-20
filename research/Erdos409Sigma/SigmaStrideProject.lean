import SigmaStrideEvolution
import SigmaStridePhases

/-! A dependence among the first iterates of the basis gives the same recurrence on all phases. -/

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

def Recurs (d h m : ℕ) (a q : ℕ → ℕ) :=
  ∃ c : Fin (d+1) → ℚ,∀ L, period (d+1)*h+(L+d)*h ≤ m →
    ∀ i ≤ period (d+1)*h,Follows c (phase a h i) L ∧ Follows c (phase q h i) L

lemma project [Fintype I] (g : Pattern I a q h m) :
    ∃ d ∈ range (finrank ℚ (Vec I)+1),Recurs d h m a q := by
  obtain ⟨f,C,z,v,w⟩ := g
  let x := fun n => (turn C)^[n] z
  obtain ⟨d,y,c,b⟩ := dependence _ x
  refine ⟨d,y,c,?_⟩
  intro L e i t
  have atPos (j : ℕ) (u : j<L) : atStep c (phase a h i) j ∧ atStep c (phase q h i) j := by
    have a₀ (n) (p : n≤d+1) :
        (phase a h i (j+n):ℚ)=form (f (i+j*h)).1 (x n) ∧
        (phase q h i (j+n):ℚ)=form (f (i+j*h)).2 (x n) := by
      have r := (Nat.add_le_add t (Nat.mul_le_mul_right h (by omega : j+n≤L+d))).trans e
      unfold phase
      rw [add_mul,←add_assoc] at r ⊢
      exact ⟨(v _ r).1.symm.trans (advance w z r).1,(v _ r).2.symm.trans (advance w z r).2⟩
    unfold atStep
    rw [(a₀ _ le_rfl).1,(a₀ _ le_rfl).2,form_sum _ _ b,form_sum _ _ b]
    exact ⟨sum_congr rfl fun k _ => congrArg _ (a₀ k.val k.isLt.le).1.symm,
      sum_congr rfl fun k _ => congrArg _ (a₀ k.val k.isLt.le).2.symm⟩
  exact ⟨fun j w => (atPos j w).1,fun j w => (atPos j w).2⟩

#print axioms project
end
end SigmaStride
