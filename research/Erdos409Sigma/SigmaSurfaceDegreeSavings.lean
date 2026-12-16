import SigmaSurfaceDegreeTriangle

/-! The determinant cost of eighteen triangular layers exceeds the available height. -/

namespace SigmaSurfaceDegree
noncomputable section
open Filter Finset 
open scoped Classical
open SigmaLinear (Param)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m n k p t d : ℕ}
variable {D : ℕ}

abbrev Index (m : ℕ) := Fin 18 × Tile m

def fees (k : ℕ) (s : Index m) := k+1051*s.2.1.val

lemma size_index (m : ℕ) : Fintype.card (Index m) = 9*m*(m+1) := by
  rw [Fintype.card_prod,Fintype.card_fin]
  have h := tile_card m
  linear_combination 9*h

lemma price (k m : ℕ) :
    (∑ s : Index m,fees k s)+6306*m = 9*m*(m+1)*k+6306*m^3 := by
  have c := tile_cost m
  have h := size_index m
  unfold fees
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,h,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,←Finset.mul_sum]
  linear_combination 6306*c

lemma comparison (k m : ℕ) (s : k+1=m) :
    6*(9*m*(m+1)*k+6306*m^3)+1260+252*((4*m)*(4*m+1)*(4*m+2)) <
      252*(6*(9*m*(m+1))*(4*m)) := by
  subst m
  ring_nf
  omega

lemma savings (k m : ℕ) (s : k+1=m) :
    (∑ i : Index m,fees k i)<252*SigmaPlaneDet.limit (Fintype.card (Index m)) (4*m) := by
  have h := comparison k m s
  rw [size_index]
  unfold SigmaPlaneDet.limit
  have c := price k m
  omega

#print axioms size_index
#print axioms price
#print axioms comparison
#print axioms savings
end
end SigmaSurfaceDegree
