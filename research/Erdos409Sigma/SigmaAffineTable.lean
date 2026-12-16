import SigmaAffineDigits
import SigmaAffineCubic
import SigmaAffineRoot

/-! Evaluate the eight constraints on a box of nine scalar coefficients. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}
variable {f g : Fin 4 → ℤ}
variable {p p' : Params R}

def col (p : Fin 4 → Digit R 512) : Fin 4 → ℤ := fun i => (p i).val
def out (T V W : ℤ[X]) (p : Params R) :=
  T*cubic (col p.2.1) + C (p.1.val:ℤ)*W - V*cubic (col p.2.2)

structure Table (R : ℤ) (T V W : ℤ[X]) : Prop where
  big : 8 ≤ R
  dt : T.natDegree ≤ 4
  dv : V.natDegree ≤ 4
  dw : W.natDegree ≤ 4
  t : ∀ i : Fin 8,Size R 30 (T.eval i.val)
  v : ∀ i : Fin 8,Size R 30 (V.eval i.val)
  w : ∀ i : Fin 8,Size R 30 (W.eval i.val)

lemma Table.degree (h : Table R T V W) (p : Params R) : (out T V W p).natDegree ≤ 7 := by
  unfold out
  apply (natDegree_sub_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  · exact natDegree_mul_le.trans (Nat.add_le_add h.dt (cubic_deg _))
  · apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    exact h.dw.trans (by decide)
  exact natDegree_mul_le.trans (Nat.add_le_add h.dv (cubic_deg _))

lemma Table.small (h : Table R T V W) (p : Params R) (i : Fin 8) :
    Size R 550 ((out T V W p).eval (i.val:ℤ)) := by
  have e (f : Fin 4 → Digit R 512) : Size R (512+4) ((cubic (col f)).eval (i.val:ℤ)) :=
    cubic_eval_small (fun j => digit_size h.big (f j)) (.eight h.big i)
  simp only [out,eval_sub,eval_add,eval_mul,eval_C]
  exact ((((h.t i).mul (e p.2.1)).add ((digit_size h.big p.1).mul (h.w i))).sub
    ((h.v i).mul (e p.2.2))).raise (by decide)

def Table.code (h : Table R T V W) (p : Params R) (i : Fin 8) : Digit R 551 :=
  encode (h.small p i)

lemma Table.collision (h : Table R T V W) :
    ∃ p p' : Params R,p ≠ p' ∧ out T V W p = out T V W p' := by
  have u : ¬Function.Injective h.code :=
    fun g => (more h.big).not_ge (Fintype.card_le_of_injective _ g)
  unfold Function.Injective at u
  push Not at u
  obtain ⟨p,p',e,n⟩ := u
  refine ⟨p,p',n,sub_eq_zero.mp (grid _ ?_ (fun i : Fin 8 => ?_))⟩
  · exact ((natDegree_sub_le _ _).trans (max_le (h.degree p) (h.degree p'))).trans_lt (by decide)
  rw [eval_sub]
  exact sub_eq_zero.mpr (enc_eq _ _ (congrFun e i))

#print axioms Table.degree
#print axioms Table.small
#print axioms Table.collision
end
end SigmaAffineLift
