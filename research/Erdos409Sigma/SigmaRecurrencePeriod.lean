import SigmaRecurrencePool

/-! If a fixed initial stretch of positive powers all belong to the finite set, a nonzero root has a uniformly bounded period. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}

def tests (d : ℕ) := (finite d).toFinset.card+1

def period (d : ℕ) := (tests d).factorial

lemma periodic (u : z≠0) (h : ∀ i : ℕ,0 < i → i ≤ tests d → z^i∈Pool d) :
    z^(period d) = 1 := by
  let s := (finite d).toFinset
  have r : s.card < (range (tests d)).card := by
    rw [card_range]; exact Nat.lt_succ_self _
  obtain ⟨i,m,j,n,t,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=fun i => z^(i+1)) r (fun i a => (finite d).mem_toFinset.mpr
      (h _ (Nat.succ_pos i) (mem_range.mp a)))
  have b (k l : ℕ) (a : k < l) (w : l < tests d) (v : z^(k+1)=z^(l+1)) :
      z^(period d)=1 := by
    have x : (l-k) ∣ period d := Nat.dvd_factorial (by omega) (by omega)
    have y : z^(l-k)=1 := by
      apply mul_left_cancel₀ (pow_ne_zero (k+1) u)
      rw [mul_one,←pow_add,show k+1+(l-k)=l+1 by omega,v]
    obtain ⟨c,f⟩ := x
    rw [f,pow_mul,y,one_pow]
  exact (lt_or_gt_of_ne t).elim (fun a => b i j a (mem_range.mp n) e)
    (fun a => b j i a (mem_range.mp m) e.symm)

#print axioms periodic
end
end SigmaRecurrence
