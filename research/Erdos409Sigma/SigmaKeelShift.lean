import SigmaKeelMove

/-! A single translation persists for every overlapping pair of later states in the trace. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

lemma located (b : Trace w I a Y 5 m y) (l : j≤ m) (q : 2≤ y)
    (d : |z|≤(y:ℤ)) : step a (taylor z (path w I j))=taylor z (path w I (j+1)) := by
  obtain ⟨A,Q,R,r,_,i,o⟩ := b.factor j l
  have v : Safe (input A Q R) (a:ℤ) y := by
    rw [i]
    simpa using (b.state j (by omega)).safe
  have t : |((a:ℤ):ℝ)-((a:ℤ)+z:ℤ)|≤(y:ℝ) := by
    push_cast
    rw [abs_sub_comm,add_sub_cancel_left,←Int.cast_abs]
    exact_mod_cast d
  have f := transfer (r.plan v (by exact_mod_cast q) t)
  rw [←i,←o,move_input,move_output,f.step_eq]

lemma follow (b : Trace w I a Y 5 m y) (v : h+j≤ m+1) (q : 2≤ y)
    (d : |z|≤(y:ℤ)) (e : path w I h=taylor z I) :
    path w I (h+j)=taylor z (path w I j) := by
  induction j with
  | zero => exact e
  | succ j ih =>
    have r := located (z:=0) b (j:=h+j) (by omega) q (by simp)
    rw [taylor_zero,taylor_zero] at r
    rw [←Nat.add_assoc,←r,ih (by omega),located b (by omega) q d]

#print axioms located
#print axioms follow
end
end SigmaKeel
