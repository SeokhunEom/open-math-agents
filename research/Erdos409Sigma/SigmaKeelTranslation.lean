import SigmaKeelSlope

/-! An affine return with small denominator must be a non-reflected integral translation of a quintic. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

variable {f : ℚ[X]}

lemma integral (d : f.natDegree≤1) (v : f.coeff 1=1) (p : eval (a:ℚ) f=y)
    (e : up Q=(up P).comp f) : Q=taylor ((y:ℤ)-a) P := by
  have h := eq_X_add_C_of_natDegree_le_one d
  rw [v,C_1,one_mul] at h
  have j : f.coeff 0=((y:ℤ)-a:ℤ) := by
    rw [h,eval_add,eval_X,eval_C] at p
    push_cast
    linarith
  apply SigmaFoam.up_inj
  rw [e,h,j,taylor_apply,up,up,map_comp,Polynomial.map_add,map_X,map_C]
  rfl

theorem translation (v : Trace w I a Y 5 m y) (g : Segment L m Y)
    (e : SigmaTrio.Distinct M B₀ (Y 0)) (d : 0< I.natDegree) (i : 0< h) (j : h≤ m)
    (o : f.natDegree≤1) (p : eval (a:ℚ) f=n)
    (c : up (path w I h)=(up I).comp f) (l : 5*h*((f.coeff 1).den^5+1)< L) :
    I.natDegree=5 ∧ path w I h=taylor ((n:ℤ)-a) I := by
  have b : I.natDegree≤5 := (v.state 0 (by omega)).small
  obtain ⟨t,r⟩ := (run v g e d (show h≤ m+1 by omega)).slope d b o c l
  have j := b.antisymm (t i)
  rw [j] at r
  exact ⟨j,integral o (fifth_one r) p c⟩

#print axioms integral
#print axioms translation
end
end SigmaKeel
