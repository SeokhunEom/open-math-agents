import SigmaAffineSize

/-! The nine coefficient boxes contain more points than eight enlarged boxes for the values. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}

abbrev Digit (R : ℤ) (k : ℕ) := Fin (R^k).toNat
abbrev Params (R : ℤ) :=
  Digit R 512 × (Fin 4 → Digit R 512) × (Fin 4 → Digit R 512)

lemma digit_lt (i : Digit R k) : (i.val:ℤ)<R^k := by
  have b := i.isLt
  omega

lemma digit_size (p : 8 ≤ R) (i : Digit R k) : Size R k (i.val:ℤ) := by
  refine ⟨p,?_⟩
  rw [abs_of_nonneg (by omega)]
  exact (digit_lt i).le

lemma digit_diff (p : 8 ≤ R) (i j : Digit R k) : Size R k ((i.val:ℤ)-j.val) := by
  have a := digit_lt i
  have b := digit_lt j
  exact ⟨p,abs_le.mpr (by omega)⟩

def encode (h : Size R k x) : Digit R (k+1) := by
  refine ⟨(x+R^k).toNat,?_⟩
  have u := h.bound
  have t : 0 < R^k := pow_pos h.pos _
  have v : 3*R^k ≤ R^(k+1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by have := h.big;omega) t.le
  have := le_abs_self x
  omega

lemma enc_eq (h : Size R k x) (g : Size R k y) (c : encode h = encode g) : x=y := by
  have a := (abs_le.mp h.bound).1
  have b := (abs_le.mp g.bound).1
  have t : (x+R^k).toNat = (y+R^k).toNat := congrArg Fin.val c
  omega

set_option exponentiation.threshold 5000 in
lemma more (p : 8 ≤ R) :
    Fintype.card (Fin 8 → Digit R 551) < Fintype.card (Params R) := by
  have h : 1 < R.toNat := by omega
  have eq (d : ℕ) : (R^d).toNat = R.toNat^d := by
    apply Int.natCast_inj.mp
    rw [Int.toNat_of_nonneg (pow_nonneg (by omega : (0:ℤ) ≤ R) d),Int.natCast_pow,
      Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ R)]
  simp only [Params,Digit,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    eq,←pow_mul,←pow_add]
  exact Nat.pow_lt_pow_right h (by decide)

#print axioms digit_lt
#print axioms digit_size
#print axioms digit_diff
#print axioms enc_eq
#print axioms more
end
end SigmaAffineLift
