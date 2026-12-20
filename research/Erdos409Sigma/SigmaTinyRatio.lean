import Mathlib

/-! Small rational scalings have no prime factors beyond the box. -/

namespace SigmaTiny
noncomputable section
open Filter Finset
open scoped Classical
variable {K L a q d m : ℕ} {t y : ℚ}

def Thin (K : ℕ) (y : ℚ) :=
  ∃ m d : ℕ,0 < m ∧ m ≤ K ∧ 0 < d ∧ d ≤ K ∧ (y = (m:ℚ)/d ∨ y = -((m:ℚ)/d))

lemma Thin.unit (h : Thin K y) {p : ℕ} [Fact p.Prime] (l : K < p) :
    padicNorm p y=1 := by
  obtain ⟨m,d,a,b,c,e,t⟩ := h
  have f : padicNorm p ((m:ℚ)/d)=1 := by
    rw [padicNorm.div,(padicNorm.nat_eq_one_iff m).mpr
      (fun w => (b.trans_lt l).not_ge (Nat.le_of_dvd a w)),
      (padicNorm.nat_eq_one_iff d).mpr (fun w => (e.trans_lt l).not_ge (Nat.le_of_dvd c w)),div_one]
  rcases t with rfl|rfl
  · exact f
  rw [padicNorm.neg]
  exact f

lemma Thin.le (h : Thin K y) : y ≤ (K:ℚ) := by
  obtain ⟨m,d,a,b,c,_,t⟩ := h
  rcases t with rfl|rfl
  · apply le_trans _ (show (m:ℚ) ≤ K by exact_mod_cast b)
    exact div_le_self (by positivity) (by exact_mod_cast c)
  exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)

lemma signed (y : ℚ) :
    y=(y.num.natAbs:ℚ)/y.den ∨ y= -((y.num.natAbs:ℚ)/y.den) := by
  rcases Int.natAbs_eq y.num with g|g
  · left
    rw [←Int.cast_natCast (R:=ℚ),←g,Rat.num_div_den]
  right
  rw [←Int.cast_natCast (R:=ℚ),←neg_div,←Int.cast_neg,←g,Rat.num_div_den]

#print axioms Thin.unit
#print axioms Thin.le
#print axioms signed
end
end SigmaTiny
