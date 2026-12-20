import SigmaJetsExpansion

/-! Univariate coefficient systems with multiplicative convolution. -/

namespace SigmaJets
noncomputable section
open Filter Finset Module OAI.NumberTheory.Transcendence.Fields
open scoped Classical
variable {L : Type} [Field L] [CharZero L] {K : Subfield L} {I : Type} [Fintype I]
variable {z : I → L} {x y : L} {n m : ℕ}

open Nat

structure System (K : Subfield L) where
  eval : ℕ → L → L
  start : ∀ x, eval 0 x=x
  add : ∀ n x y,eval n (x+y)=eval n x+eval n y
  scale : ∀ n (c : K) x,eval n (c*x)=c*eval n x
  prod : ∀ n x y,eval n (x*y)=∑ i∈antidiagonal n, eval i.1 x * eval i.2 y

def flow (D : Derivation K L L) : System K where
  eval := part D
  start x := by simp [part]
  add n x y := by
    have e : D^[n] (x+y)=D^[n] x+D^[n] y := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
    rw [part,e,add_div];rfl
  scale n c x := by
    have e : D^[n] (c.val*x)=c.val*D^[n] x := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [Function.iterate_succ_apply',ih]
        exact D.toLinearMap.map_smul c (D^[n] x)
    rw [part,e,mul_div_assoc];rfl
  prod := product D

variable (F : System K)

omit [CharZero L] in
lemma System.sum {J : Type} (n : ℕ) (s : Finset J) (x : J → L) :
    F.eval n (∑ i∈s,x i)=∑ i∈s,F.eval n (x i) := by
  induction s using Finset.induction_on with
  | empty =>
    have e := F.add n 0 0
    simp only [zero_add,left_eq_add] at e
    simpa using e
  | @insert i s h ih => rw [sum_insert h,sum_insert h,F.add,ih]

#print axioms flow
#print axioms System.sum
end
end SigmaJets
