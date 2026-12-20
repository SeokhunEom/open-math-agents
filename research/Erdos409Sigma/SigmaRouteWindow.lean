import SigmaRouteSource

/-! Transport the finite list of generators and each marked implication to the enlarged level. -/

namespace SigmaRoute
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constants plain)
open SigmaLookup (Small rate rate_top)
open SigmaRange (Dash)
open SigmaQuint (Offset origin here pick next node zero)
open SigmaGenericPair (variableAt)
open SigmaTri (field val source)
open SigmaPackBox (width)
variable {d k m n : ℕ} {u : Ultrafilter ℕ} {N V L J : ℕ → ℕ} {l : Tendsto N u atTop}
variable {A Q : ℕ → ℕ → ℕ} {T : Set (U u)} {x : U u}

theorem Source.window (l : Tendsto N u atTop) (w : Source u N d A Q) :
    Window u (power d N) d A Q := by
  refine ⟨w.pos,w.segment l,?_⟩
  intro v
  have s := w.series l
  obtain ⟨T,h⟩ := s.closed l
  have e (x : U u) : x∈field v T ↔ x∈field l T := field_power w.pos l
  refine ⟨T,h.finite,?_,(e _).mpr h.initial,?_⟩
  · intro x t
    rcases h.sub t with rfl|⟨j,rfl⟩
    · refine ⟨origin A Q,?_,rfl⟩
      filter_upwards [w.chain (zero l)] with i b
      exact (b.1 0 (Nat.zero_le _)).2.2.2.2.2.2.trans (Nat.le_self_pow (by decide : 5≠0) _)
    refine ⟨pick Q j,?_,rfl⟩
    filter_upwards [w.chainAt j] with i b
    obtain ⟨p,_,_,_,_,_,z⟩ := b.1 (j.val i) (Nat.le_succ _)
    exact (Nat.le_self_pow (by decide : 2≠0) _).trans ((Nat.le_mul_of_pos_left _ p.pos).trans
      (z.trans (Nat.le_self_pow (by decide : 5≠0) _)))
  intro j z
  obtain ⟨q,a,b⟩ := h.step j ((e _).mp z)
  exact ⟨(e _).mpr q,(e _).mpr a,(e _).mpr b⟩

lemma Window.natural (w : Window u N d A Q) (j : Offset u N) :
    SigmaBox.Natural u N (here A j) ∧ SigmaBox.Natural u N (here Q j) := by
  have f := (w.chain j).mono fun i h => h.1 (j.val i) (Nat.le_succ _)
  refine ⟨⟨pick A j,?_,rfl⟩,pick Q j,?_,rfl⟩
  · filter_upwards [f] with i b
    obtain ⟨_,q,_,_,_,_,z⟩ := b
    exact (Nat.le_mul_of_pos_right _ (pow_pos q.pos _)).trans z
  filter_upwards [f] with i b
  obtain ⟨p,_,_,_,_,_,z⟩ := b
  exact (Nat.le_self_pow (by decide : 2≠0) _).trans ((Nat.le_mul_of_pos_left _ p.pos).trans z)

#print axioms Source.window
#print axioms Window.natural
end
end SigmaRoute
