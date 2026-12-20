import SigmaStrideRank

/-! Interlace quasipolynomials on all phases of an arbitrary positive stride. -/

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

def phase (a : ℕ → ℕ) (h i : ℕ) := fun n => a (i+n*h)

def span (r h : ℕ) := horizon (r*h) r (period r*h)

lemma pieces (w : 0<h) (t : span (d+1) h ≤ L)
    (u : tests (d+1)*m ≤ L) (v : (m*B+1)^(d+1)<2^m)
    (e : ∀ i ≤ period (d+1)*h,Follows c (phase a h i) L)
    (b : ∀ i ≤ period (d+1)*h+(L+d)*h,a i ≤ B) :
    ∃ A,Table (d+1) (period (d+1)*h) ((d+1)*h) a A := by
  have y (i) (j : i ≤ period (d+1)*h) :
      ∃ f : ℚ[X],f.natDegree ≤ d+1 ∧ ∀ n ≤ period (d+1)*h+3*(d+1)+1,
        f.eval (n:ℚ) = (a ((d+1)*h+i+period (d+1)*h*n):ℚ) := by
    obtain ⟨f,r,z⟩ := (e i j).pieces
      (fun s m => b _ (Nat.add_le_add j (Nat.mul_le_mul_right h m))) u v (d+1) le_rfl
    refine ⟨f,r,fun n g => ?_⟩
    have p : d+1+period (d+1)*n ≤ L := by
      apply le_trans _ t
      unfold span horizon
      have y := Nat.le_mul_of_pos_right (period (d+1)) w
      exact Nat.add_le_add
        ((Nat.le_mul_of_pos_right (d+1) w).trans (Nat.le_add_right _ _)) (Nat.mul_le_mul y g)
    rw [z n p,phase,show i+(d+1+period (d+1)*n)*h=(d+1)*h+i+period (d+1)*h*n by ring]
  choose! A x y using y
  refine ⟨fun i => if i≤period (d+1)*h then A i else 0,?_,?_⟩
  · intro i
    split
    · exact x i ‹_›
    simp
  intro i e
  rw [ite_eq_left e]
  exact y i e

#print axioms pieces
end
end SigmaStride
