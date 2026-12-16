import SigmaRecurrenceQuasiPolynomial

/-! Collect the residue classes of one coordinate on a common bounded square of parameters. -/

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

def horizon (k d p : ℕ) := k+p+p*(p+3*d+1)

structure Table (d p k : ℕ) (a : ℕ → ℕ) (A : ℕ → ℚ[X]) : Prop where
  low : ∀ i,(A i).natDegree ≤ d
  value : ∀ i ≤ p,∀ n ≤ p+3*d+1,(A i).eval (n:ℚ)=a (k+i+p*n)

lemma Follows.table (h : Follows c a L) (b : ∀ i ≤ L+d,a i ≤ B)
    (u : tests (d+1)*m ≤ L) (v : (m*B+1)^(d+1)<2^m)
    (t : horizon (d+1) (d+1) (period (d+1)) ≤ L) :
    ∃ A,Table (d+1) (period (d+1)) (d+1) a A := by
  choose A j w using fun i => h.pieces b u v (d+1+i) (Nat.le_add_right _ _)
  refine ⟨A,j,fun i a n r => w i n (le_trans ?_ t)⟩
  exact Nat.add_le_add (Nat.add_le_add_left a _) (Nat.mul_le_mul_left _ r)

lemma Table.big (h : Table d p k a A)
    (s : ∀ i ≤ horizon k d p,(a i).Prime ∧ p+1<a i)
    (t : i ≤ p) : Large p (A i) := by
  intro n r
  have e : k+i+p*n ≤ horizon k d p :=
    Nat.add_le_add (Nat.add_le_add_left t _) (Nat.mul_le_mul_left _ (by omega))
  exact ⟨_,(s _ e).1,(s _ e).2,h.value i t n (by omega)⟩

#print axioms Follows.table
#print axioms Table.big
end
end SigmaRecurrence
