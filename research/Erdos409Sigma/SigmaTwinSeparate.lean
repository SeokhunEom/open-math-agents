import SigmaTwinLift

/-! Three different evaluations cannot be distinguished by a ring generated modulo two by one square-zero direction. -/

namespace SigmaTwin
noncomputable section
open Finset
open scoped Classical
variable {I S : Type} [CommRing S] {A : Subring (I → ℚ)}
variable {i j k : I} {v : A}

def Bounded (A : Subring (I → ℚ)) := ∀ z : A, ∀ i, padicNorm 2 (z.val i) ≤ 1

def sep (A : Subring (I → ℚ)) (i j : I) := ∃ z : A,z.val i ≠ z.val j

def diff (A : Subring (I → ℚ)) (i j : I) : A →+ ℚ where
  toFun z := z.val i - z.val j
  map_zero' := sub_self _
  map_add' a b := by
    change (a.val i+b.val i)-(a.val j+b.val j) = _
    abel

lemma Bounded.diff_le (d : Bounded A) (z : A) (i j : I) :
    padicNorm 2 (diff A i j z) ≤ 1 :=
  padicNorm.sub.trans (max_le (d z i) (d z j))

lemma Bounded.distinct (d : Bounded A) (h : Spanned v) (p : sep A i j) :
    v.val i ≠ v.val j := by
  intro e
  obtain ⟨z,u⟩ := p
  exact u (sub_eq_zero.mp (h.lift (diff A i j) (sub_self (1:ℚ)) (sub_eq_zero.mpr e)
    one_pos (fun t => d.diff_le t i j) z))

def minor (v : A) (i j k : I) : A →+ ℚ where
  toFun z := diff A i j z*diff A i k v-diff A i k z*diff A i j v
  map_zero' := by simp
  map_add' a b := by rw [map_add,map_add];ring

lemma Bounded.minor_le (d : Bounded A) (z : A) (i j k : I) :
    padicNorm 2 (minor v i j k z) ≤ 1 := by
  apply padicNorm.sub.trans
  apply max_le <;> rw [padicNorm.mul] <;>
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (d.diff_le ..)).trans (d.diff_le ..)

theorem Bounded.two (d : Bounded A) (h : Spanned v) (p : sep A i j)
    (q : sep A i k) (r : sep A j k) : False := by
  have e := h.lift (minor v i j k)
    (by simp [minor,diff]) (by simp [minor,mul_comm]) one_pos
    (fun t => d.minor_le t i j k) (v^2)
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (d.distinct h p))
    (sub_ne_zero.mpr (d.distinct h q))) (sub_ne_zero.mpr (d.distinct h r))
  change (v.val i^2-v.val j^2)*(v.val i-v.val k)-
    (v.val i^2-v.val k^2)*(v.val i-v.val j)=0 at e
  linear_combination e

#print axioms Bounded.diff_le
#print axioms Bounded.distinct
#print axioms Bounded.minor_le
#print axioms Bounded.two
end
end SigmaTwin
