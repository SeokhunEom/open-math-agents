import SigmaDriverLongest
import SigmaDriverRead

/-! The maximal path cannot stop at a short index, even when the scalar varies. -/

namespace SigmaDriver
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad constants plain atIndex)
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)

open SigmaMinor (Bounded Rich cap)
open SigmaIndex (Mark Ratio Feasible Safe View)
open SigmaPad (Guard Anchor)
open SigmaForecast (Duo readAt Program)
open SigmaTree
open SigmaProbes (lift sample form Cube Relations tensor equation)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] {Z : I → U u}
variable {M : ℕ → Model I} {D : ℕ → ℕ → Duo I} {n : ℕ → ℕ}
variable {A Q : ℕ → ℕ → ℕ} {d k : ℕ}
variable {W : ℕ → (Cube I → ℚ) → Prop} {o : ℕ → I → ℚ}
variable {e f : ℕ → Duo I} {m : ℕ → ℕ}

theorem Data.program (g : Data l Z M W o A Q) :
    ∃ E,∀ b,Dash u N b → Program l b Z A Q E := by
  obtain ⟨n,D,w,t⟩ := g.longest
  obtain ⟨E,s,a⟩ := g.read_all w
  have large : ¬Dash u N n := by
    intro v
    have m := v.small l
    have b : ∀ᶠ i in u,readAt (E i (n i)) (sample Z i) (A i (n i)) (Q i (n i)) := by
      filter_upwards [a,w] with i h q
      rw [←h _ (Nat.lt_succ_self (n i))]
      exact q.1.read _ (Nat.lt_succ_self _)
    obtain ⟨f,c,r⟩ := g.next n v _ ((s.pair m).map fun z => z.1 z.2) b
    have y := g.trial (n:=n+1)
      ((s.pair (m.pair c)).map fun z => extend z.1 (z.2.1+1) z.2.2)
      ((v.succ l).small l) (by
        filter_upwards [w,a,r,g.big _ (v.succ l)] with i h q u₁ z
        exact h.1.more q u₁.1 z u₁.2.1 u₁.2.2)
    obtain ⟨i,q,d⟩ := (y.and (v.succ l 1)).exists
    exact Nat.not_succ_le_self _ (t i _ _ (by simpa using d) q)
  refine ⟨E,fun b p => ⟨g.free,s,?_⟩⟩
  have v : ∀ᶠ i in u,b i ≤ n i := by
    by_contra no
    exact large (p.mono ((Ultrafilter.eventually_not.mpr no).mono fun _ t => (not_le.mp t).le))
  filter_upwards [w,a,v] with i h q r
  intro j b
  have e := Nat.lt_succ_of_le (b.trans r)
  rw [←q _ e]
  exact h.1.read j e

#print axioms Data.program
end
end SigmaDriver
