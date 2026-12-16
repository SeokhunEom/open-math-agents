import SigmaPowerLower

/-! In six steps the first height controls every height up to a constant factor. Equality of states propagates forward. -/

namespace SigmaPowerStarts
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Chain)
open SigmaPairTarget (unique_pair)
open SigmaPowerFamily (Family Bound)
variable {d m N X T b k i j L : ℕ} {a q r c : ℕ → ℕ}
variable {Q A : ℕ → ℕ → ℕ} {S : Finset ℕ}

lemma next (p : Chain N L a q) (w : Chain N L c r) (h : j<L)
    (e : c j*r j^2=a j*q j^2) :
    c (j+1)*r (j+1)^2=a (j+1)*q (j+1)^2 := by
  obtain ⟨f,g⟩ := unique_pair (p.1 j h.le).2.1 (p.1 j h.le).1 (w.1 j h.le).2.1 e
  apply Nat.add_right_cancel (m:=1)
  rw [p.2 _ h,w.2 _ h,f,g]

lemma propagate (p : Chain N 6 a q) (w : Chain N 6 c r) (h : i≤j) (b : j≤6)
    (e : c i*r i^2=a i*q i^2) : c j*r j^2=a j*q j^2 := by
  induction j,h using Nat.le_induction with
  | base => exact e
  | succ j _ ih => exact next p w b (ih (by omega))

lemma grow (p : Chain N 6 a q) (u : j≤6) :
    a j*q j^2≤6^6*(a 0*q 0^2) := by
  suffices a j*q j^2≤6^j*(a 0*q 0^2) from
    this.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) u))
  induction j with
  | zero => simp
  | succ j ih =>
    have x := (p.1 j (by omega)).1.pos
    have y := (p.1 j (by omega)).2.1.pos
    have l : q j≤q j^2 := Nat.le_self_pow (by decide) _
    have v : q j^2+q j+1≤3*q j^2 := by omega
    have f := Nat.mul_le_mul (show a j+1≤2*a j by omega) v
    rw [←p.2 _ u,show 2*a j*(3*q j^2)=6*(a j*q j^2) by ring] at f
    rw [pow_succ' 6 j,mul_assoc]
    exact (Nat.le_succ _).trans (f.trans (Nat.mul_le_mul_left _ (ih (by omega))))

lemma height (p : Chain N 6 a q) (t : (6^6)^(20*d)≤N)
    (h : (a 0*q 0^2)^(20*d)≤N^(3*(20*d)+1)) (u : j≤6) :
    (a j*q j^2)^(10*d)≤N^(3*(10*d)+1) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,←pow_mul,show 10*d*2=20*d by ring,show (3*(10*d)+1)*2=3*(20*d)+1+1 by ring,
    pow_succ' N]
  apply (Nat.pow_le_pow_left (grow p u) _).trans
  rw [mul_pow]
  exact Nat.mul_le_mul t h

#print axioms next
#print axioms propagate
#print axioms grow
#print axioms height
end
end SigmaPowerStarts
