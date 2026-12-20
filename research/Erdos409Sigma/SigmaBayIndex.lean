import SigmaBayTrajectories

/-! Using the lower growth theorem, the quotient of the starting index by the level is subpower. -/

namespace SigmaBay
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}
open SigmaGaps (lag Later Apart spread intervals shorter occurs)
variable {i : ℕ}

lemma index (s : Sample u x V H K p) (miss : ∀ j,¬Squarefree (x j)) :
    Dash u V (fun i => p i/V i) := by
  rintro (_|k)
  · simpa using s.top.eventually (eventually_ge_atTop 1)
  let d := k+1
  obtain ⟨T,b⟩ := SigmaQuint.growth d (by unfold d;omega)
  filter_upwards [cap s d,s.top.eventually (eventually_gt_atTop T)] with i h t
  by_cases a : p i< V i
  · rw [Nat.div_eq_of_lt a,zero_pow (Nat.succ_ne_zero _)]
    exact Nat.zero_le _
  have e := (b (p i) (by omega) x s.chain miss).le.trans h
  have y : 0< p i/V i := Nat.div_pos (by omega) (by omega)
  have w : 0< V i := by omega
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul]
  apply (Nat.pow_le_pow_right y (show (k+1)*2≤5*d-1 by unfold d;omega)).trans
  apply Nat.le_of_mul_le_mul_right _ (show 0< V i^(5*d-1) by positivity)
  rw [←mul_pow,←pow_add,show 2+(5*d-1)=5*d+1 by unfold d;omega]
  exact (Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _).trans e

#print axioms index
end
end SigmaBay
