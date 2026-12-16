import SigmaTiltPart

/-! Pack the eighteen layers as a polynomial of degree at most seventeen in the last variable. -/

namespace SigmaTilt
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {K L S : Type} [Field K] [Field L] [CommRing S]
open SigmaSurfaceDegree (Tile Index fst snd total together)
variable {m : ℕ}

def pack (c : Index m → K) : Form K :=
  ∑ j : Fin 18,monomial j.val (part c j)

lemma read_pack (c : Index m → K) (j : Fin 18) :
    (pack c).coeff j.val=part c j := by
  rw [pack,finsetSum_coeff,sum_eq_single j]
  · simp
  · intro k _ e
    simp [coeff_monomial,Fin.val_ne_of_ne e]
  · simp

lemma pack_ne_zero (c : Index m → K) (h : ∃ s,c s ≠ 0) : pack c≠0 := by
  obtain ⟨⟨j,t⟩,e⟩ := h
  intro g
  apply e
  rw [←read_part c j t,←read_pack,g]
  simp

lemma pack_limit (c : Index m → K) : (pack c).natDegree ≤ 17 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [←C_mul_X_pow_eq_monomial]
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

#print axioms read_pack
#print axioms pack_ne_zero
#print axioms pack_limit
end
end SigmaTilt
