import SigmaGapsWide

/-! Measure the gain of an increasing sequence in a fixed dyadic interval. -/

namespace SigmaGaps
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}

def base2 (x : ℕ) := 2^Nat.log 2 x

def locate (n x : ℕ) := n*x/base2 x

def charge (n x y : ℕ) := min n (n*(y-x)/x)

lemma area {x : ℕ} (h : 0<n) : locate n x < 2*n := by
  have a := Nat.lt_pow_succ_log_self (by decide : 1<2) x
  rw [pow_succ'] at a
  apply (Nat.div_lt_iff_lt_mul (by unfold base2;positivity)).mpr
  exact (Nat.mul_lt_mul_of_pos_left a h).trans_eq (by unfold base2;ring)

lemma ordered {x y z : ℕ} (a : 0<x) (b : x≤y) (c : y≤z)
    (w : Nat.log 2 x=Nat.log 2 z) :
    locate n x+charge n x y≤locate n z := by
  have g : base2 z=base2 x := congrArg (fun j => 2^j) w.symm
  have v : base2 x ≤ x := Nat.pow_log_le_self 2 a.ne'
  unfold locate
  rw [g]
  apply (Nat.le_div_iff_mul_le (by unfold base2;positivity)).mpr
  have q : charge n x y * base2 x ≤ n*(y-x) :=
    (Nat.mul_le_mul (min_le_right _ _) v).trans (Nat.div_mul_le_self _ _)
  rw [add_mul]
  apply (Nat.add_le_add (Nat.div_mul_le_self _ _) q).trans
  rw [←mul_add,Nat.add_sub_of_le b]
  exact Nat.mul_le_mul_left _ c

lemma slow {x y : ℕ} (a : 0<x) (h : charge n x y<n) :
    n/(charge n x y+1)*(y-x) < x := by
  have g : n*(y-x)<(charge n x y+1)*x := by
    apply (Nat.div_lt_iff_lt_mul a).mp
    unfold charge at *
    omega
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (charge n x y+1))
  rw [←mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_div_le n _)) g

#print axioms area
#print axioms ordered
#print axioms slow
end
end SigmaGaps
