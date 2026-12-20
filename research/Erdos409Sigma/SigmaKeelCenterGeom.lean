import SigmaKeelCenterUnit

/-! Each geometric sum, regardless of exponent, changes the normalized coefficient by one reciprocal slope. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

lemma center_geom (v : (L:ℤ)< eval t Q) (k : ℕ) :
    center (geom Q (k+1))=((k:ℚ)+1)*center Q+change Q := by
  induction k with
  | zero => simpa only [geom,mul_one,Nat.cast_zero,zero_add,one_mul] using center_add Q
  | succ k ih =>
    have q := pos_factor v
    have r := geom_gain v (k+1)
    have j : (Q*geom Q (k+1)).natDegree≠1 := by
      rw [natDegree_mul q r.finish,r.degree,natDegree_pow]
      by_cases h : Q.natDegree=0
      · simp [h]
      have p : 0<(k+1)*Q.natDegree := Nat.mul_pos (Nat.succ_pos k) (Nat.pos_of_ne_zero h)
      omega
    have u₀ : change (Q*geom Q (k+1))=0 := ite_eq_right j
    rw [geom,center_add,center_mul q r.finish,ih,u₀,
      Nat.cast_succ]
    ring

lemma center_series (v : (L:ℤ)< eval t Q) (j : 0< k) :
    center (geom Q k)=center (Q^k)+change Q := by
  cases k with
  | zero => omega
  | succ k => rw [center_geom v,center_pow (pos_factor v),Nat.cast_succ]

#print axioms center_geom
#print axioms center_series
end
end SigmaKeel
