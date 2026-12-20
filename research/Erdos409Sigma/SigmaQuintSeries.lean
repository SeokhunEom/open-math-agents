import SigmaQuintWindow

/-! Subpower chains form a single system of cells, with the same initial variable at every horizon. -/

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
open SigmaVojta (U)
variable {A Q : ℕ → ℕ → ℕ} {l : Tendsto N u atTop}

abbrev zero (l : Tendsto N u atTop) : Offset u N :=
  ⟨fun _ => 0,fun k => l.eventually (eventually_ge_atTop (0^k))⟩

lemma Window.series (l : Tendsto N u atTop) (w : Window u N d A Q) :
    Series u N (floor d) (origin A Q) (pick (u:=u) (N:=N) Q) (pick A) (next Q) (next A) := by
  have g := w.chain (zero l)
  refine ⟨?_,?_,?_,?_,?_,w.many⟩
  · filter_upwards [l.eventually (eventually_ge_atTop (2^((5*d+1)*2)))] with i h
    exact lower w.pos h
  · filter_upwards [l.eventually (eventually_ge_atTop 1)] with i h
    exact le d _ h
  · filter_upwards [g] with i h
    obtain ⟨p,q,_⟩ := h.1 0 (Nat.zero_le _)
    exact Nat.mul_pos p.pos (pow_pos q.pos _)
  · filter_upwards [g] with i h
    exact (h.1 0 (Nat.zero_le _)).2.2.2.2.2.2.2
  intro j
  filter_upwards [w.chain j, ((top w.pos).comp l).eventually (eventually_ge_atTop 256)]
    with i h t
  exact cell t h

#print axioms Window.series
end
end SigmaQuint
