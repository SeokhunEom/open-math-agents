import SigmaRouteGrid

/-! For all short horizons simultaneously, typical terms in the sampled chain grow slowly. -/

namespace SigmaRoute
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaTables (Broad plain)
open SigmaGaps (Population pos)
open SigmaQuint (Offset origin floor)
open SigmaHarvest (start stop code bill slot)
variable {u : Ultrafilter ℕ} {N M J p : ℕ → ℕ} {d k i j n B : ℕ}
variable {X A Q : ℕ → ℕ → ℕ} {a q : ℕ → ℕ}

lemma Grid.charge (z : Grid u N p d A Q) (h : Dash u N M) (a : ∀ᶠ i in u,0< M i) :
    Dash u N (bill N p M (values A Q)) := by
  apply SigmaGaps.spread (P:=fun i => p i+M i≤ N i) (C:=2) (y:=slot N p (values A Q))
    z.pop.top z.pop.full (z.listed h a)
  · intro i j g t e r m
    have q : p i≠p j := fun x => m (z.pop.separate i j e x)
    rcases lt_or_gt_of_ne q with w|w
    · exact .inl (z.disjoint t e r w)
    exact .inr (z.disjoint g e.symm r.symm w)
  filter_upwards [z.inside h,z.pop.top.eventually (eventually_gt_atTop 0)] with i e x
  exact ⟨e,SigmaGaps.area x⟩

lemma Grid.slow (z : Grid u N p d A Q) (h : Dash u N M) (a : ∀ᶠ i in u,0< M i) :
    ∀ᶠ i in u,floor 1 (N i)*(stop (values A Q) p M i-start (values A Q) p i) <
      start (values A Q) p i := by
  have w := z.charge h a
  filter_upwards [SigmaGaps.cuts z.pop.top w (5*1),SigmaGaps.shorter z.pop.top w,z.pop.mid]
    with i p₁ g e
  exact (Nat.mul_le_mul_right _ (SigmaQuint.upper p₁)).trans_lt
    (SigmaGaps.slow ((z.chain i).positive (i:=p i) (by omega)) g)

lemma Grid.wide (z : Grid u N p d A Q) :
    Broad u N (origin (shifted A p) (shifted Q p)) := by
  apply SigmaTables.broad_of_full z.pop.full
  refine ⟨{i | N i≤4*p i ∧ 2*p i≤ N i},Ultrafilter.mem_coe.mp z.pop.mid,?_⟩
  intro i g j f h e
  apply z.pop.separate i j h
  change N i≤4*p i ∧ 2*p i≤ N i at g
  change N j≤4*p j ∧ 2*p j≤ N j at f
  simp only [origin,shifted,Nat.add_zero,←(z.same i j h).1,←(z.same i j h).2] at e
  change value (A i) (Q i) (p i)=value (A i) (Q i) (p j) at e
  rcases lt_trichotomy (p i) (p j) with a|a|a
  · exact ((z.chain i).strict a (by omega)).ne e |>.elim
  · exact a
  exact ((z.chain i).strict a (by omega)).ne e.symm |>.elim

#print axioms Grid.charge
#print axioms Grid.slow
#print axioms Grid.wide
end
end SigmaRoute
