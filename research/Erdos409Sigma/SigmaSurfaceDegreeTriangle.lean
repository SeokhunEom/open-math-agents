import SigmaPlaneDetCost

/-! The triangular array of monomials and its total degree. -/

namespace SigmaSurfaceDegree
noncomputable section
open Filter Finset 
open scoped Classical
open SigmaLinear (Param)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m n k p t d : ℕ}
variable {D : ℕ}

abbrev Tile (m : ℕ) := Σ i : Fin m,Fin (i.val+1)

def fst (s : Tile m) := s.2.val
def snd (s : Tile m) := s.1.val-s.2.val

lemma total (s : Tile m) : fst s + snd s = s.1.val := by
  unfold fst snd
  omega

lemma together {x y : Tile m} (a : fst x=fst y) (b : snd x=snd y) : x=y := by
  have k := total x
  rw [a,b,total] at k
  rcases x with ⟨i,u⟩
  rcases y with ⟨j,v⟩
  have e : j=i := Fin.ext k
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext a)

lemma card_sum (m : ℕ) : 2*(∑ j∈range m,(j+1))=m*(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih]
    ring

lemma degree_sum (m : ℕ) : 3*(∑ j∈range m,(j+1)*j)+m=m^3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,mul_add]
    calc
      _ = 3*(∑ j∈range m,(j+1)*j)+m + (3*((m+1)*m)+1) := by ring
      _ = _ := by rw [ih];ring

lemma tile_card (m : ℕ) : 2*Fintype.card (Tile m)=m*(m+1) := by
  unfold Tile
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1),card_sum]

lemma tile_cost (m : ℕ) : 3*(∑ s : Tile m,s.1.val)+m=m^3 := by
  rw [Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (i+1)*i),degree_sum]

#print axioms total
#print axioms together
#print axioms card_sum
#print axioms degree_sum
#print axioms tile_card
#print axioms tile_cost
end
end SigmaSurfaceDegree
