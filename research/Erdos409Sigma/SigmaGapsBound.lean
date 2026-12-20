import SigmaGapsPack
import SigmaGapsPrice

/-! At full density any family of disjoint labelled intervals has subpower lengths. -/

namespace SigmaGaps
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}

lemma spread (L : Tendsto N u atTop) (a : Full u N) (m : Small u N plain c)
    (v : Apart N c P y b) (w : ∀ᶠ i in u,P i ∧ y i<C*N i) :
    Dash u N b := by
  rintro (_|d)
  · simpa only [pow_zero] using L.eventually (eventually_ge_atTop 1)
  by_contra f
  obtain ⟨V,r,s⟩ := listed m (d+1)
  let Y := {i | (P i ∧ y i<C*N i) ∧ c i∈V (N i) ∧ ¬b i^(d+1)≤N i}
  apply a Y (Ultrafilter.mem_coe.mp (w.and (s.and (Ultrafilter.eventually_not.mpr f))))
  intro k
  filter_upwards [r (k*(C+1)),eventually_gt_atTop 0] with n g p
  intro T h
  let D := k*(C+1)*(V n).card
  have o : D≤n := (Nat.le_self_pow (Nat.succ_ne_zero d) D).trans g
  apply cheap (s:=k) (C:=C) (d:=(V n).card) p
  refine pack v ?_ (Nat.succ_le_succ o)
  intro i z
  obtain ⟨⟨⟨l,b⟩,j,t⟩,e⟩ := h i z
  rw [e] at b j t
  exact ⟨l,e,j,b,lt_of_not_ge fun u => t ((Nat.pow_le_pow_left u _).trans g)⟩

#print axioms spread
end
end SigmaGaps
