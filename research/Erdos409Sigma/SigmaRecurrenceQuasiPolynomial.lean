import SigmaRecurrenceProgression
import SigmaRecurrenceCompanion

/-! Any scalar sequence of sufficiently many bounded nonnegative integers satisfying a rational linear recurrence agrees on the tail with a quasipolynomial of fixed period. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}
variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}

lemma Follows.box (h : Follows c a L) (b : ∀ i ≤ L+d,a i ≤ B) (t : n ≤ L) :
    Box (companion c) (block d a 0) n B := by
  intro i g j
  refine ⟨_,b (i+j.val) (by omega),?_⟩
  rw [h.orbit (g.le.trans t)]
  rfl

theorem Follows.pieces (h : Follows c a L) (b : ∀ i ≤ L+d,a i ≤ B)
    (u : tests (d+1)*m ≤ L) (v : (m*B+1)^(d+1)<2^m) (k : ℕ) (t : d+1 ≤ k) :
    ∃ f : ℚ[X],f.natDegree ≤ d+1 ∧ ∀ i : ℕ,k+period (d+1)*i ≤ L →
      f.eval (i:ℚ) = (a (k+period (d+1)*i):ℚ) := by
  obtain ⟨f,r,e⟩ := (h.box b u).progression v t 0
  refine ⟨f,r,fun i s => ?_⟩
  rw [e,h.orbit s]
  simp [block]

#print axioms Follows.box
#print axioms Follows.pieces
end
end SigmaRecurrence
