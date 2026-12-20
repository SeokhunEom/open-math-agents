import SigmaCrossGraphCount

/-! For a fixed polynomial the relevant prime pairs are determined by the first coordinate. -/

namespace SigmaCross
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Next Chain)
open SigmaTall (limit limit_spec high high_spec high_le)
variable {e d m n N M i j a q r b B x z h : ℕ}
variable {A Q : ℕ → ℕ} {S T : Finset ℕ}
open Polynomial
open SigmaRigidPaths (Seen Matches charts)
open SigmaTurning (Frame total)
variable {P : ℚ[X]} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}

def graph (e N : ℕ) (P : ℚ[X]) :=
  (range (N^2+1) ×ˢ range (N^3+1)).filter fun z =>
    (P.natDegree=2 ∨ P.natDegree=3) ∧ P.eval (z.1:ℚ)=(z.2:ℚ) ∧
      z.2 ≤ ceiling e N P.natDegree

lemma graph_bound (a : charts_ok e N 2) (b : charts_ok e N 3) (P : ℚ[X]) :
    (graph e N P).card ≤ limit (2*e) N := by
  rcases (graph e N P).eq_empty_or_nonempty with h|⟨w,h⟩
  · rw [h,card_empty];exact Nat.zero_le _
  have k : charts_ok e N P.natDegree := by
    rcases (mem_filter.mp h).2.1 with f|f
    · rwa [f]
    rwa [f]
  obtain ⟨S,j,u⟩ := k P rfl
  apply le_trans _ j
  apply card_le_card_of_injOn Prod.fst
  · intro z g
    obtain ⟨m,_,p,t⟩ := mem_filter.mp g
    exact u _ _ (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp m).1)) p t
  intro x g y l f
  have w : x.1=y.1 := f
  exact Prod.ext w (Nat.cast_injective (R:=ℚ) (by
    rw [←(mem_filter.mp g).2.2.1,←(mem_filter.mp l).2.2.1,w]))

#print axioms graph_bound
end
end SigmaCross
