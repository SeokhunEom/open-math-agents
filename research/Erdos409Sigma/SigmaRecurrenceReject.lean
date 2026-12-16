import SigmaRecurrenceTransition
import SigmaRecurrenceStrict

/-! Two linear recurrences with rational coefficients cannot generate a sufficiently long prime chain in a sufficiently small box. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}
variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}
open SigmaTranslatedPrime (state phi Large Cycle)
variable {F G : ℚ[X]} {A Q : ℕ → ℚ[X]} {i j : ℕ}

def need (d : ℕ) := horizon d d (period d)

theorem reject {b : Fin (d+1) → ℚ} (r : Follows c a L) (t : Follows b q L)
    (z : ∀ i ≤ L+d,a i ≤ B ∧ q i ≤ B)
    (p : ∀ i ≤ L,(a i).Prime ∧ (q i).Prime ∧
      period (d+1)+1 < a i ∧ period (d+1)+1 < q i)
    (s : ∀ i < L,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1))
    (u : tests (d+1)*m ≤ L) (v : (m*B+1)^(d+1)<2^m) (g : need (d+1) ≤ L) :
    False := by
  obtain ⟨A,h⟩ := r.table (fun j l => (z j l).1) u v g
  obtain ⟨Q,y⟩ := t.table (fun j l => (z j l).2) u v g
  have e : 0 < period (d+1) := Nat.factorial_pos _
  have c (i : ℕ) (l : i < period (d+1)) : Large (period (d+1)) (A i) ∧
      Large (period (d+1)) (Q i) :=
    ⟨h.big (fun i w => ⟨(p i (w.trans g)).1,(p i (w.trans g)).2.2.1⟩) l.le,
      y.big (fun i w => ⟨(p i (w.trans g)).2.1,(p i (w.trans g)).2.2.2⟩) l.le⟩
  have f := fun j w => h.rule y (fun i r => s i (r.trans_le g)) (i:=j) w
  exact SigmaTranslatedPrime.impossible ⟨e,c,f,h.back y,active e c f (h.back y)⟩

#print axioms reject
end
end SigmaRecurrence
