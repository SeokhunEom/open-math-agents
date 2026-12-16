import SigmaPaintMove

/-! Compute the change in the product of determinants across a partition into bases. -/

namespace SigmaPaint
noncomputable section
open Matrix Module Finset
open scoped Classical
variable {I J T : Type} [Fintype J] [DecidableEq J]
variable [Fintype I] [Fintype T]

def Same (R P : Matrix I J ℤ) : Prop :=
  ∀ f : J → I, (R.submatrix f id).det = 0 ↔ (P.submatrix f id).det = 0

def volume (g : T × J ≃ I) (R : Matrix I J ℤ) :=
  (∏ t, (R.submatrix (fun j => g (t,j)) id).det).natAbs

lemma step (g : T × J ≃ I) (R : Matrix I J ℤ) (S : Finset I) :
    ∃ (P : Matrix I J ℤ) (k : ℕ), k ≤ modRank R S ∧ Same R P ∧
    2^S.card * volume g P = 2^(k*Fintype.card T) * volume g R := by
  obtain ⟨P,k,e,u⟩ := move R S
  refine ⟨P,k,e,?_,?_⟩
  · intro f
    have h : 0 < ∏ j,weight S (f j) :=
      Finset.prod_pos fun j _ => weight_pos S (f j)
    have v := congrArg (fun z : ℤ => z = 0) (u f).symm
    simpa only [mul_eq_zero,h.ne',ne_eq,not_false_eq_true,false_or,
      pow_ne_zero k (show (2 : ℤ) ≠ 0 by decide)] using Iff.of_eq v
  have w := Finset.prod_congr (s₁ := univ) rfl
    (fun (t : T) _ => u (fun j => g (t,j)))
  have x : (∏ t, ∏ j, weight S (g (t,j))) = 2^S.card := by
    rw [←Fintype.prod_prod_type (fun z : T × J => weight S (g z)),Equiv.prod_comp,
      price_total]
  rw [prod_mul_distrib,prod_mul_distrib,x,prod_const,card_univ,←pow_mul] at w
  simpa only [Int.natAbs_mul,Int.natAbs_pow,show (2 : ℤ).natAbs = 2 from rfl,
    volume] using congrArg Int.natAbs w

#print axioms step
end
end SigmaPaint
