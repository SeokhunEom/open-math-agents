import SigmaRecurrenceBox

/-! Realize consecutive windows of a rational linear recurrence as an orbit of a companion operator. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}
variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}

def atStep (c : Fin (d+1) → ℚ) (a : ℕ → ℕ) (i : ℕ) :=
  (a (i+(d+1)) : ℚ)=∑ j,c j*(a (i+j.val):ℚ)

def Follows (c : Fin (d+1) → ℚ) (a : ℕ → ℕ) (L : ℕ) :=
  ∀ i < L,atStep c a i

def companion (c : Fin (d+1) → ℚ) : Module.End ℚ (Space (d+1)) where
  toFun x j := if h : j.val < d then x ⟨j.val+1,by omega⟩ else ∑ i,c i*x i
  map_add' x y := by
    funext j
    simp only [Pi.add_apply]
    split
    · rfl
    simp only [mul_add,sum_add_distrib]
  map_smul' r x := by
    funext j
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    split
    · rfl
    simp only [mul_sum,mul_left_comm r]

def block (d : ℕ) (a : ℕ → ℕ) (n : ℕ) : Space (d+1) := fun j => a (n+j.val)

lemma Follows.orbit (h : Follows c a L) (t : k ≤ L) :
    ((companion c)^k) (block d a 0)=block d a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,ih (by omega)]
    funext j
    change (if w : j.val < d then block d a k ⟨j.val+1,by omega⟩ else
      ∑ i,c i*block d a k i) = _
    split
    · simp only [block,show k+1+j.val=k+(j.val+1) by omega]
    next v =>
      have e : k+1+j.val=k+(d+1) := by omega
      simp only [block,e]
      exact (h k t).symm

#print axioms Follows.orbit
end
end SigmaRecurrence
