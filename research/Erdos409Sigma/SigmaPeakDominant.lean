import SigmaPeakPrecision
import SigmaPeakError

/-! Failure of the integral bound is visible in the discrepancy tensor. -/

namespace SigmaPeak
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}

theorem dominant (uo : Test p m J o) (ua : Test p m J a) (uq : Test p m J q)
    (s : n≤ m) (x : padicNorm p (form (tensor b r r) (cube J n))=c)
    (y : 1<c) :
    padicNorm p (form (equation o a q b r) (cube J n))=c := by
  have t := uo.tri uo uo s
  have h := ua.add uo
  have v := bound (bound (h.tri uq uq s) (h.tri uq uo s)) (h.tri uo uo s)
  have e := subBound t v
  rw [equation,form_sub,form_add,form_add,form_add,add_sub_assoc]
  have l := (e.trans_lt y).trans_eq x.symm
  rw [padicNorm.add_eq_max_of_ne l.ne',max_eq_left l.le,x]

#print axioms dominant
end
end SigmaPeak
