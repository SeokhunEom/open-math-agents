import SigmaFreshRecover
import SigmaFreshFamily

/-! Group short windows by length, residue and dyadic scale of the initial value. -/

namespace SigmaFresh
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}
open SigmaGaps (Population first pos cut)
open SigmaRewind (Series)
open SigmaVojta.Orbit (Chain)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {X₀ A Q : ℕ → ℕ → ℕ} {a₁ q₁ x x' : ℕ}

abbrev initial (X : ℕ → ℕ → ℕ) (p M : ℕ → ℕ) := fun i => X i (start p M i)
abbrev finalValue (X : ℕ → ℕ → ℕ) (p M : ℕ → ℕ) := fun i => X i (last p M i)
abbrev bill (N p M : ℕ → ℕ) (X : ℕ → ℕ → ℕ) :=
  fun i => SigmaGaps.charge (N i) (initial X p M i) (finalValue X p M i)
abbrev slot (N p M : ℕ → ℕ) (X : ℕ → ℕ → ℕ) :=
  fun i => SigmaGaps.locate (N i) (initial X p M i)
abbrev code (p M : ℕ → ℕ) (X : ℕ → ℕ → ℕ) :=
  fun i => (M i,start p M i%len M i,Nat.log 2 (initial X p M i))

lemma Family.listed (z : Family u N p X₀) (h : Dash u N M) :
    Small u N plain (code p M X₀) := by
  have r : Dash u N (fun i => start p M i%len M i) :=
    (length z.pop.top h).mono (.of_forall fun _ => (Nat.mod_lt _ (by unfold len;omega)).le)
  have b : Dash u N (fun i => Nat.log 2 (initial X₀ p M i)) :=
    (fromSlow z.pop.top (SigmaReach.logs 4)).mono
      ((z.limit h).mono fun _ e => (Nat.log_mono_right e).trans (Nat.le_succ _))
  exact (h.small z.pop.top).pair ((r.small z.pop.top).pair (b.small z.pop.top))

lemma Family.disjoint (z : Family u N p X₀)
    (r : N i=N j) (e : code p M X₀ i=code p M X₀ j) (h : start p M i < start p M j) :
    slot N p M X₀ i+bill N p M X₀ i ≤ slot N p M X₀ j := by
  obtain ⟨a,b⟩ := Prod.mk.inj e
  obtain ⟨g,t⟩ := Prod.mk.inj b
  have c : len M i=len M j := by unfold len;rw [a]
  rw [←c] at g
  have w : last p M i ≤ start p M j := Nat.ModEq.add_le_of_lt g h
  unfold slot bill
  rw [←r]
  refine SigmaGaps.ordered ?_ ?_ ?_ t
  · exact Nat.zero_lt_one.trans ((z.orbit i).gt _)
  · exact (z.orbit i).inc.monotone (Nat.le_add_right _ _)
  unfold initial finalValue
  rw [←z.same i j r]
  exact (z.orbit i).inc.monotone w

#print axioms Family.listed
#print axioms Family.disjoint
end
end SigmaFresh
