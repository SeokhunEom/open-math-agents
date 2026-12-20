import SigmaQuintSeries

/-! Use only observed coordinates whose input states lie in the common field. -/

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
open SigmaBox (locus Natural)
variable {T : Set (U u)} {j : Offset u N} {x₀ : U u}

abbrev here (A : ℕ → ℕ → ℕ) (j : Offset u N) := val u (pick A) j
abbrev node (A Q : ℕ → ℕ → ℕ) (j : Offset u N) := here A j * here Q j^2
abbrev Captures (l : Tendsto N u atTop) (A Q : ℕ → ℕ → ℕ) (T : Set (U u)) :=
  SigmaTri.Closed l (origin A Q) (pick (u:=u) (N:=N) Q) (pick A) (next Q) (next A) T
def rows (l : Tendsto N u atTop) (A Q : ℕ → ℕ → ℕ) (T : Set (U u)) :=
  {x : U u | x=1 ∨ ∃ j : Offset u N,node A Q j∈field l T ∧ (x=here A j ∨ x=here Q j)}

lemma first (h : Captures l A Q T) : node A Q (zero l)∈field l T := by
  have a := h.initial
  change SigmaUltralog.N u (fun i => A i 0*Q i 0^2)∈field l T at a
  rw [SigmaRank.eval_state] at a
  exact a

lemma row_locus (w : Window u N d A Q) (h : Captures l A Q T)
    (e : x₀∈rows l A Q T) : x₀∈locus l T := by
  rcases e with rfl|⟨b,p,rfl|rfl⟩
  · refine ⟨one_mem _,fun _ => 1,l.eventually (eventually_atTop.2 ⟨1,fun n a =>
      one_le_pow₀ a⟩),?_⟩
    unfold variableAt
    simp only [Nat.cast_one]
    exact map_one (SigmaVojta.liftQ u)
  · exact (SigmaBox.cell_locus (w.series l) h p).1
  exact (SigmaBox.cell_locus (w.series l) h p).2.1

#print axioms first
#print axioms row_locus
end
end SigmaQuint
