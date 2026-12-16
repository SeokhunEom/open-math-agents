import SigmaPaintCompress

/-! Use integral centered indicators for a family of events that are pairwise independent or negatively correlated outside identical residue cells. -/

namespace SigmaHash
noncomputable section
open Finset
open scoped Classical
variable {Ω I R T H : Type} [Fintype Ω] {p : ℕ}

structure Trial (p : ℕ) (Y : Ω → I → Prop) (r : I → R) : Prop where
  one : ∀ i, p*(univ.filter fun w => Y w i).card = Fintype.card Ω
  two : ∀ i j, r i ≠ r j → p^2*(univ.filter fun w => Y w i ∧ Y w j).card ≤ Fintype.card Ω

def hit (Y : Ω → I → Prop) (i : I) (w : Ω) : ℤ := if Y w i then 1 else 0

def centered (p : ℕ) (Y : Ω → I → Prop) (i : I) (w : Ω) : ℤ := (p : ℤ)*hit Y i w-1

variable {Y : Ω → I → Prop} {r : I → R}

lemma corr (h : Trial p Y r) (i j : I) :
    ∑ w, centered p Y i w * centered p Y j w =
      (p:ℤ)^2*(univ.filter fun w => Y w i ∧ Y w j).card - Fintype.card Ω := by
  have u (i : I) : (p:ℤ)*∑ w, hit Y i w = Fintype.card Ω := by
    simp only [hit,←Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast h.one i
  have v : ∑ w,hit Y i w * hit Y j w =
      ((univ.filter fun w => Y w i ∧ Y w j).card:ℤ) := by
    have a (w) : hit Y i w * hit Y j w = if Y w i ∧ Y w j then 1 else 0 := by
      by_cases k : Y w i <;> simp [hit,k]
    simp only [a,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have g (w) : centered p Y i w * centered p Y j w =
      (p:ℤ)^2*(hit Y i w * hit Y j w) - p*hit Y i w - p*hit Y j w + 1 := by
    unfold centered
    ring
  simp only [g,sum_add_distrib,sum_sub_distrib,←mul_sum,u,v,sum_const,card_univ,
    nsmul_eq_mul,mul_one]
  ring

lemma bound (h : Trial p Y r) (i j : I) :
    ∑ w, centered p Y i w * centered p Y j w ≤
    if r i = r j then (p:ℤ)*Fintype.card Ω else 0 := by
  rw [corr h]
  split
  · have m : (univ.filter fun w => Y w i ∧ Y w j).card ≤
        (univ.filter fun w => Y w i).card := by
      apply card_le_card
      intro w a
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2.1⟩
    refine (sub_le_self _ (by positivity)).trans ?_
    exact_mod_cast (show p^2*(univ.filter fun w => Y w i ∧ Y w j).card ≤ p*Fintype.card Ω by
      rw [sq,mul_assoc]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left p m).trans (h.one i).le))
  next e =>
    apply sub_nonpos.mpr
    exact_mod_cast h.two i j e

#print axioms corr
#print axioms bound
end
end SigmaHash
