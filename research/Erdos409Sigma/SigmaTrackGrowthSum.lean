import SigmaTrackGrowthNarrow

/-! All but fewer than N of the 256N blocks give a factor of at least 256 in total. -/

namespace SigmaTrackGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r : ℕ} {V : Finset ℕ}

lemma total {y : ℕ → ℕ} (m : Monotone y) (p : 0 < N)
    (h : ((range (256*N)).filter fun i => N*(y (i+1)-y i) < y 0).card < N) :
    256*y 0 ≤ y (256*N) := by
  let P := fun i => N*(y (i+1)-y i) < y 0
  let U := (range (256*N)).filter (fun i => ¬ P i)
  have e : ((range (256*N)).filter P).card+U.card=256*N :=
    (card_filter_add_card_filter_not (s:=range (256*N)) P).trans (card_range _)
  have l : N*255 ≤ U.card := by
    change ((range (256*N)).filter P).card < N at h
    omega
  have b : ∑ _i ∈ U,y 0 ≤ ∑ i ∈ U,N*(y (i+1)-y i) :=
    sum_le_sum fun i hi => le_of_not_gt (mem_filter.mp hi).2
  rw [sum_const,smul_eq_mul] at b
  have a := (Nat.mul_le_mul_right _ l).trans
    (b.trans (sum_le_sum_of_subset (filter_subset _ (range (256*N)))))
  rw [←Finset.mul_sum,sum_range_tsub m,Nat.mul_assoc] at a
  have o := Nat.le_of_mul_le_mul_left a p
  have := m (Nat.zero_le (256*N))
  omega

#print axioms total
end
end SigmaTrackGrowth
