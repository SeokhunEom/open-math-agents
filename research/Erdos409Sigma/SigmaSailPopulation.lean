import SigmaSailBlock

/-! Retain a separate start for every rich block of the original orbit. -/

namespace SigmaSail
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (step_formula)
open SigmaHeavy (Balanced Simple Rough Patch)
open SigmaTrio (Distinct Fourth)
open SigmaQuota (degree)
variable {a q r t y c n M H w i j k b d B L : ℕ} {x : ℕ → ℕ}

def starts (M B H : ℕ) (x : ℕ → ℕ) (n : ℕ) :=
  (range (n+1)).filter fun b => b+H≤ n ∧ Run M B H x b

lemma count (s : Chain x) (m : 256≤ M) (z : B^degree≤ M^(degree+1)) (h : 0< H)
    (v : SigmaTrio.Many M B H x b n) (d : x n≤ M^7) :
    M<2*(starts M B H x n).card := by
  obtain ⟨c,_,u,g⟩ := v
  let f := fun j => c+j*(3*H+3)
  let S := (range (2*M)).filter fun i => SigmaTrio.Rich M B H x (f i)
  have bounds (i : ℕ) (p : i∈S) : f i+(3*H+3)≤ n := by
    have t := Nat.mul_le_mul_right (3*H+3) (mem_range.mp (mem_filter.mp p).1)
    rw [Nat.succ_mul] at t
    unfold f
    omega
  choose! w t using fun i (p : i∈S) => part s m z h (mem_filter.mp p).2 (bounds i p) d
  refine lt_of_lt_of_le g (Nat.mul_le_mul_left _ (card_le_card_of_injOn w ?_ ?_))
  · intro i p
    obtain ⟨_,e,j⟩ := t i p
    have := bounds i p
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,j⟩
  intro i p j r e
  obtain ⟨a,q,_⟩ := t i p
  obtain ⟨a',q',_⟩ := t j r
  refine SigmaTrio.disjoint (c:=c) (i:=i) (j:=j) (L:=3*H+3)
    (u:=w i-f i) (v:=w j-f j) (by omega) (by omega) ?_
  change f i+(w i-f i)=f j+(w j-f j)
  omega

#print axioms starts
#print axioms count
end
end SigmaSail
