import SigmaTranslatedPrimeChange
import SigmaTranslatedPrimeCeiling

/-! The degree equals the sum of reciprocal slopes of the linear coordinates. This rules out translated cycles of any degree with the indicated prime samples. -/

namespace SigmaTranslatedPrime
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

lemma Cycle.identity (c : Cycle p A Q) (e : (state (A 0) (Q 0)).natDegree=d+1) :
    ∑ i ∈ range p,(contribution (A i)+contribution (Q i)) = (d+1:ℕ) := by
  let X i := state (A i) (Q i)
  have t (i : ℕ) (s : i < p) := change_state (c.big i s).1 (c.big i s).2
    (c.degrees s).1 (c.degrees s).2 ((c.equal_degree i s.le).trans e) (c.rule i s)
  have l (i : ℕ) (s : i≤p) : (X i).leadingCoeff=(X 0).leadingCoeff := by
    induction i with
    | zero => rfl
    | succ i ih => exact (t i s).1.trans (ih (by omega))
  have b : (X 0).leadingCoeff≠0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt c.active)
  apply mul_left_cancel₀ b
  rw [mul_sum]
  calc
    _ = ∑ i ∈ range p,((X (i+1)).coeff d-(X i).coeff d) := by
      refine sum_congr rfl fun i g => ?_
      rw [←l i (mem_range.mp g).le]
      exact (t i (mem_range.mp g)).2.symm
    _ = (X p).coeff d-(X 0).coeff d := sum_range_sub (fun i => (X i).coeff d) p
    _ = _ := by rw [show X p=taylor 1 (X 0) from c.back,translated e,mul_comm]

theorem impossible (c : Cycle p A Q) : False := by
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero c.active.ne'
  have z := c.ceiling
  rw [c.identity e] at z
  have l : d+1 ≤ 2 := by exact_mod_cast z
  have p := c.degrees c.pos
  rw [degree (c.big _ c.pos).1 (c.big _ c.pos).2] at e
  omega

#print axioms Cycle.identity
#print axioms impossible
end
end SigmaTranslatedPrime
