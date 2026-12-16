import SigmaHashScaleUp

/-! Sparsity passes to sufficiently large subfamilies. The light residue cells satisfy the required variance bound. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
open SigmaHash SigmaPaint MvPolynomial
variable {H : Type} [Fintype H] {P : Finset ℕ} {E : ℕ}

omit [Fintype H] in
lemma pull {J : Type} [Fintype J] (x : I → H → ℕ) (f : J ↪ I)
    {c d L : ℕ} (hc : 0 < c) (h : Sparse x D L)
    (s : Fintype.card I ≤ c * Fintype.card J) (l : c*k ≤ L) (t : d ≤ D) :
    Sparse (x ∘ f) d k := by
  intro q hq hn
  have v : q ∈ restrictDegree H ℚ D := (mem_restrictDegree _ _ _).mpr
    (fun u hu j => ((mem_restrictDegree _ _ _).mp hq u hu j).trans t)
  have b := (h q v hn).trans s
  apply Nat.le_of_mul_le_mul_left _ hc
  rw [←mul_assoc]
  refine (Nat.mul_le_mul l ?_).trans b
  apply card_le_card_of_injOn f
  · intro j m
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
  exact f.injective.injOn

lemma light (r : I → R) (K p : ℕ) :
    Light r (good r K p) (K*p) (Fintype.card I) := by
  intro i hi
  refine (Nat.mul_le_mul_left _ ?_).trans (mem_filter.mp hi).2
  exact card_le_card (filter_subset_filter _ (subset_univ _))

#print axioms pull
#print axioms light
end
end SigmaSieveHash
