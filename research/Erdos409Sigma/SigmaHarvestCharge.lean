import SigmaHarvestSample

/-! At equal levels and labels, the normalized growth intervals for different centers are disjoint. -/

namespace SigmaHarvest
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaTables (Broad plain)
open SigmaGaps (Population first pos)
open SigmaVojta.Orbit (Chain)
open SigmaFresh (arr bases left right)
open SigmaQuint (Window Offset)
open SigmaPin (limit)
variable {u : Ultrafilter ℕ} {N M J p : ℕ → ℕ} {d k i j : ℕ}
variable {X : ℕ → ℕ → ℕ}

abbrev bill (N p M : ℕ → ℕ) (X : ℕ → ℕ → ℕ) (i : ℕ) :=
  SigmaGaps.charge (N i) (start X p i) (stop X p M i)
abbrev slot (N p : ℕ → ℕ) (X : ℕ → ℕ → ℕ) (i : ℕ) :=
  SigmaGaps.locate (N i) (start X p i)

lemma Sample.disjoint (z : Sample u N p d X)
    (r : N i=N j) (e : code p M X i=code p M X j) (h : p i < p j) :
    slot N p X i+bill N p M X i ≤ slot N p X j := by
  obtain ⟨a,b⟩ := Prod.mk.inj e
  obtain ⟨g,t⟩ := Prod.mk.inj b
  rw [←a] at g
  have w : p i+M i ≤ p j := Nat.ModEq.add_le_of_lt g h
  unfold slot bill
  rw [←r]
  refine SigmaGaps.ordered ?_ ?_ ?_ t
  · exact Nat.zero_lt_one.trans ((z.orbit i).gt _)
  · exact (z.orbit i).inc.monotone (Nat.le_add_right _ _)
  unfold start stop
  rw [←z.same i j r]
  exact (z.orbit i).inc.monotone w

lemma Sample.charge (z : Sample u N p d X) (h : Dash u N M) (a : ∀ᶠ i in u,0< M i) :
    Dash u N (bill N p M X) := by
  apply SigmaGaps.spread (P:=fun _ => True) (C:=2) (y:=slot N p X)
    z.pop.top z.pop.full (z.listed h a)
  · intro i j _ _ e r m
    have q : p i≠p j := fun x => m (z.pop.separate i j e x)
    rcases lt_or_gt_of_ne q with w|w
    · exact .inl (z.disjoint e r w)
    exact .inr (z.disjoint e.symm r.symm w)
  filter_upwards [z.pop.top.eventually (eventually_gt_atTop 0)] with i x
  exact ⟨trivial,SigmaGaps.area x⟩

#print axioms Sample.disjoint
#print axioms Sample.charge
end
end SigmaHarvest
