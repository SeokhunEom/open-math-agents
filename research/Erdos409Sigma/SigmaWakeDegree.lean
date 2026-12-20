import SigmaWakeCritical

/-! Every nonconstant polynomial passes the critical-point test at every positive power. -/

namespace SigmaWake
noncomputable section
open Polynomial
variable {k : ℕ} {P : ℚ[X]} {R : Type} [Field R] [CharZero R]
variable {t a : R}

lemma passes (u : 0< k) (d : 0< P.natDegree) : test k P≠0 := by
  have p : P≠0 := by rintro rfl; simp at d
  have q : P-1≠0 := by
    intro h
    rw [sub_eq_zero.mp h,natDegree_one] at d
    exact (lt_irrefl _ d)
  have z : (P-1).natDegree=P.natDegree := by
    simpa using natDegree_sub_C (p:=P) (a:=(1:ℚ))
  have h : ((k:ℚ[X])*P*(P-1)).natDegree=P.natDegree+P.natDegree := by
    rw [natDegree_mul (mul_ne_zero (Nat.cast_ne_zero.mpr u.ne') p) q,z,
      ←map_natCast (C : ℚ →+* ℚ[X]) k,natDegree_C_mul (Nat.cast_ne_zero.mpr u.ne')]
  have w := natDegree_mul_le (p:=X) (q:=derivative P)
  rw [natDegree_X] at w
  have b := natDegree_derivative_lt (p:=P) d.ne'
  intro e
  rw [test,add_eq_zero_iff_eq_neg] at e
  rw [e,natDegree_neg] at h
  omega

#print axioms passes
end
end SigmaWake
