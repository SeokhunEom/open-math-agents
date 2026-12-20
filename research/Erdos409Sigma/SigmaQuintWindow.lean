import SigmaQuintScale
import SigmaBoxClosed
import SigmaSieveAll

/-! A common scale for all chains up to a subpower offset at a random center. -/

namespace SigmaQuint
noncomputable section
open Filter Finset
open scoped Classical
variable {n x b d k : ℕ} {u : Ultrafilter ℕ} {N J : ℕ → ℕ}
open SigmaTables (Broad constants)
open SigmaSieve (Chain)
open SigmaRank (Cell)
open SigmaTri (Series val source field)
open SigmaGenericPair (variableAt)

variable {A Q : ℕ → ℕ → ℕ} {l : Tendsto N u atTop}

abbrev Offset (u : Ultrafilter ℕ) (N : ℕ → ℕ) :=
  {j : ℕ → ℕ // ∀ k : ℕ,∀ᶠ i in u,j i^k ≤ N i}

abbrev pick (A : ℕ → ℕ → ℕ) (j : Offset u N) (i : ℕ) := A i (j.val i)
abbrev next (A : ℕ → ℕ → ℕ) (j : Offset u N) (i : ℕ) := A i (j.val i+1)
abbrev origin (A Q : ℕ → ℕ → ℕ) (i : ℕ) := A i 0 * Q i 0^2

structure Window (u : Ultrafilter ℕ) (N : ℕ → ℕ) (d : ℕ) (A Q : ℕ → ℕ → ℕ) : Prop where
  pos : 0 < d
  many : Broad u N (origin A Q)
  chain : ∀ j : Offset u N,∀ᶠ i in u,Chain (floor d (N i)) (j.val i+1) (A i) (Q i)

lemma cell {M t : ℕ} {a q : ℕ → ℕ} (m : 256 ≤ M)
    (h : Chain M (t+1) a q) : Cell M (q t) (a t) (q (t+1)) (a (t+1)) := by
  obtain ⟨pa,pq,g,_,_,_,m₁,v⟩ := h.1 t (Nat.le_succ _)
  obtain ⟨pb,pr,_,_,_,_,m₂,_⟩ := h.1 (t+1) le_rfl
  refine ⟨m,pq,pa,pr,pb.pos,g.symm,m₁,m₂,v,?_⟩
  apply Nat.add_right_cancel (m := 1)
  rw [h.2 t (Nat.lt_succ_self t)]
  unfold SigmaRank.nextVal
  ring

#print axioms cell
end
end SigmaQuint
