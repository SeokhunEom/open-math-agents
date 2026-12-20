import SigmaKeelTravel
import SigmaKeelOrientation

/-! Polynomial inputs and outputs commute with translation. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

lemma move_part (z : ℤ) (Q R : ℤ[X]) :
    taylor z (part Q R)=part (taylor z Q) (taylor z R) := by
  have h : taylor z R=1 ↔ R=1 := by
    calc taylor z R=1 ↔ taylor z R=taylor z 1 := by rw [taylor_one,C_1]
         _ ↔ R=1 := (taylor_injective z).eq_iff
  have k : taylor z Q=taylor z R ↔ Q=R := (taylor_injective z).eq_iff
  simp only [part,h,k]
  split
  · exact move_geom ..
  split
  · exact move_geom ..
  rw [taylor_mul,move_geom,move_geom]

lemma move_input (z : ℤ) (A Q R : ℤ[X]) :
    taylor z (input A Q R)=input (taylor z A) (taylor z Q) (taylor z R) := by
  rw [input,taylor_mul,taylor_pow,taylor_mul,input]

lemma move_output (z : ℤ) (A Q R : ℤ[X]) :
    taylor z (output A Q R)=output (taylor z A) (taylor z Q) (taylor z R) := by
  rw [output,map_sub,taylor_mul,map_add,taylor_one,C_1,move_part,output]

#print axioms move_part
#print axioms move_input
#print axioms move_output
end
end SigmaKeel
