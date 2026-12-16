import SigmaHashCertify

/-! An integer evaluation score has bounded height and respects residue cells. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
open SigmaHash SigmaPaint MvPolynomial
variable {H : Type} [Fintype H] {P : Finset ℕ} {E : ℕ}

def score {L : ℕ} (x : H → ℕ) (f : Cube H D → Fin L) :=
  ∑ t, (f t).val * entry x t

lemma score_mod {x y : H → ℕ} {L : ℕ} (f : Cube H D → Fin L)
    (t : ∀ j, (x j : ZMod p) = y j) : (score x f : ZMod p) = score y f := by
  simp only [score,entry,Finsupp.prod,Nat.cast_sum,Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,t]

lemma entry_le (x : H → ℕ) (t : Cube H D) (hb : 1 < B) (h : ∀ j, x j ≤ B^E) :
    entry x t ≤ B^(E*Fintype.card H*D) := by
  let s := (powers H D t).val
  have b (j) : x j ^ s j ≤ B^(E*D) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (h j) _).trans (Nat.pow_le_pow_right
      (Nat.one_le_pow _ _ (by omega)) ((powers H D t).property j))
  unfold entry Finsupp.prod
  refine (prod_le_prod (fun j _ => b j)).trans ?_
  rw [prod_const,←pow_mul]
  apply Nat.pow_le_pow_right hb.le
  rw [mul_right_comm E (Fintype.card H)]
  exact Nat.mul_le_mul_left (E*D) (card_le_univ s.support)

def scale (H : Type) [Fintype H] (E : ℕ) := E*Fintype.card H+3

lemma score_lt (x : H → ℕ) (f : Cube H D → Fin (B^D))
    (hd : 0 < D) (hb : 1 < B) (hc : (D+1)^Fintype.card H ≤ B) (h : ∀ j,x j ≤ B^E) :
    score x f < B^(scale H E * D) := by
  have v (t) : (f t).val * entry x t ≤ B^D * B^(E*Fintype.card H*D) :=
    Nat.mul_le_mul (f t).isLt.le (entry_le x t hb h)
  refine (sum_le_sum (s := univ) (fun t _ => v t)).trans_lt ?_
  rw [sum_const,card_univ,cube_card,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ hc).trans_lt ?_
  rw [←pow_add,←pow_succ']
  apply Nat.pow_lt_pow_right hb
  unfold scale
  rw [add_mul]
  omega

#print axioms score_mod
#print axioms entry_le
#print axioms score_lt
end
end SigmaSieveHash
