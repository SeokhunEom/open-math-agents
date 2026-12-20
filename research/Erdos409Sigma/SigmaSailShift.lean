import SigmaSailSample

/-! Every interior shift gives a broad starting value and a new track of all fixed successors. -/

namespace SigmaSail
noncomputable section
open Finset Filter SigmaDense SigmaVojta.Orbit
open scoped Classical
open SigmaGaps (first pos)
open SigmaTables (Broad)
variable {u : Ultrafilter ℕ} {M H K J x p : ℕ → ℕ}
open SigmaTables (plain)
open SigmaLookup (Small)
open SigmaRange (Dash)
variable {m : ℕ → ℕ}

lemma Possible.size {M n t : ℕ} (h : Possible M n t) : n≤ M^8 := by
  obtain ⟨a,q,r,y,b,w⟩ := h
  rcases w.path with ⟨d,⟨f,g⟩|⟨_,g⟩⟩|g
  · rw [d,f,mul_one]
    simpa only [one_mul] using g.cap
  · rw [d]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<3)).trans g.cap
  rw [g.eq]
  exact g.cap

def Interior (u : Ultrafilter ℕ) (H m : ℕ → ℕ) :=
  ∀ n : ℕ,∀ᶠ i in u,m i+n< H i

def states (x p m : ℕ → ℕ) (j i : ℕ) := x (p i+(m i+j))

lemma Sample.track (s : Sample u x M H K p) (v : Interior u H m) :
    Track u M (states x p m) := by
  intro j
  filter_upwards [s.runs,v j] with i e g
  exact e.steps (m i+j) g

lemma Sample.broad (s : Sample u x M H K p) (v : ∀ᶠ i in u,m i≤ H i) :
    Broad u M (fun i => x (p i+m i)) :=
  s.wide ((s.short.mono v).small s.top)

theorem Sample.recover (s : Sample u x M H K p) (v : Interior u H m) :
    Recovery s.top (states x p m) := by
  have g := s.track v
  apply restore s.top g (n:=8)
  filter_upwards [g 0] with i h
  exact ⟨lt_trans zero_lt_one (s.chain.gt _),h.size⟩

#print axioms Possible.size
#print axioms Interior
#print axioms states
#print axioms Sample.track
#print axioms Sample.broad
#print axioms Sample.recover
end
end SigmaSail
