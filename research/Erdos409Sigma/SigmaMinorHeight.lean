import SigmaCoarseSelection

/-! The absolute integer determinant is bounded polynomially in the box. -/

namespace SigmaMinor
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaCoarse
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}

def cap (I : Type) [Fintype I] (B : ℕ) := (Fintype.card I).factorial*B^(Fintype.card I)

omit [DecidableEq I] [Fintype I] in
lemma product (s : Finset I) (f : I → ℤ) (h : ∀ i,(f i).natAbs ≤ B) :
    (∏ i∈s,f i).natAbs ≤ B^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s n ih =>
    rw [prod_insert n,Int.natAbs_mul,card_insert_of_notMem n,pow_succ']
    exact Nat.mul_le_mul (h a) ih

theorem height (h : ∀ i j,(H i j).natAbs ≤ B) : H.det.natAbs ≤ cap I B := by
  rw [det_apply']
  apply le_trans (Int.natAbs_sum_le _ _)
  have v : cap I B=∑ _ : Equiv.Perm I,B^(Fintype.card I) := by
    simp [cap,Fintype.card_perm]
  rw [v]
  apply sum_le_sum
  intro σ _
  have t : ((Equiv.Perm.sign σ).val).natAbs=1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with t|t <;> simp [t]
  rw [Int.cast_id,Int.natAbs_mul,t,one_mul,←card_univ]
  exact product _ _ (fun i => h (σ i) i)

#print axioms product
#print axioms height
end
end SigmaMinor
