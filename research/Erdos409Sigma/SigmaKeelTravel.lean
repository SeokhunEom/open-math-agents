import SigmaKeelCost

/-! A quintic translation needs an accumulated normalized change of five times the shift. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

lemma travel (b : Trace w I a Y 5 m y) (g : Segment L m Y) (e : SigmaTrio.Distinct M B₀ (Y 0))
    (d : I.natDegree=5) (v : h≤ m+1) (p : 0≤ r)
    (f : ∀ j< h,∀ P : ℤ[X],P∣path w I j → |change P|≤ r) :
    |center (path w I h)-center I|≤ h*(3*r) := by
  induction h with
  | zero => simp [path_zero]
  | succ h ih =>
    have u₀ := ih (by omega) fun j e => f j (by omega)
    obtain ⟨A,Q,R,c,_,i,o⟩ := b.factor h (by omega)
    have y₀ : eval (a:ℤ) (input A Q R)=(Y h:ℤ) := by
      rw [i];exact (b.state h (by omega)).value
    obtain ⟨a₁,q₁,r₁⟩ := factors (g h (by omega)).1 y₀ c
    have l : 1<(input A Q R).natDegree := by
      rw [i,(run b g e (by omega) (show h≤ m+1 by omega)).degree,d]
      decide
    have t := cost_le a₁ q₁ r₁ l p (by rw [i];exact f _ (Nat.lt_succ_self _))
    rw [i,o] at t
    rw [Nat.cast_succ]
    rw [abs_le] at t u₀ ⊢
    constructor <;> linarith

lemma distance (b : Trace w I a Y 5 m y) (g : Segment L m Y) (e : SigmaTrio.Distinct M B₀ (Y 0))
    (d : I.natDegree=5) (v : h≤ m+1) (c : path w I h=taylor z I)
    (p : 0≤ r) (f : ∀ j< h,∀ P : ℤ[X],P∣path w I j → |change P|≤ r) :
    5*|(z:ℚ)|≤ h*(3*r) := by
  have t := travel b g e d v p f
  rw [c,center_taylor d,add_sub_cancel_left,abs_mul,abs_of_pos (by decide : (0:ℚ)<5)] at t
  exact t

#print axioms travel
#print axioms distance
end
end SigmaKeel
