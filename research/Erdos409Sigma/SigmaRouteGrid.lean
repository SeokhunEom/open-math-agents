import SigmaRoutePosition

/-! Disjoint intervals in height for a sample from the middle of each finite chain. -/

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

abbrev values (A Q : ℕ → ℕ → ℕ) (i : ℕ) := value (A i) (Q i)
abbrev shifted (A : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (i j : ℕ) := A i (p i+j)

structure Grid (u : Ultrafilter ℕ) (N p : ℕ → ℕ) (d : ℕ) (A Q : ℕ → ℕ → ℕ) : Prop where
  pop : Population u N p
  same : ∀ i j,N i=N j → A i=A j ∧ Q i=Q j
  chain : ∀ i,Chain 0 (N i^d) (N i) (A i) (Q i)

lemma Grid.inside (z : Grid u N p d A Q) (h : Dash u N M) :
    ∀ᶠ i in u,p i+M i≤ N i := by
  have w := ((SigmaRange.const z.pop.top 2).mul h) 1
  filter_upwards [w,z.pop.mid] with i e g
  rw [pow_one] at e
  omega

lemma Grid.listed (z : Grid u N p d A Q) (h : Dash u N M) (a : ∀ᶠ i in u,0< M i) :
    Small u N plain (code p M (values A Q)) := by
  have t : Dash u N (fun i => p i%M i) := h.mono (a.mono fun _ m => (Nat.mod_lt _ m).le)
  have b : Dash u N (fun i => Nat.log 2 (start (values A Q) p i)) := by
    apply (fromSlow z.pop.top (SigmaReach.logs d)).mono
    filter_upwards [z.pop.mid,z.pop.top.eventually (eventually_gt_atTop 0)] with i m v
    apply le_trans _ (Nat.le_succ _)
    apply Nat.log_mono_right
    obtain ⟨_,_,_,_,_,_,x⟩ := (z.chain i).1 (p i) (by omega)
    exact x.trans (Nat.pow_le_pow_right v (Nat.le_succ _))
  exact (h.small z.pop.top).pair ((t.small z.pop.top).pair (b.small z.pop.top))

lemma Grid.disjoint (z : Grid u N p d A Q) (x : p j+M j≤ N j)
    (r : N i=N j) (e : code p M (values A Q) i=code p M (values A Q) j) (h : p i < p j) :
    slot N p (values A Q) i+bill N p M (values A Q) i ≤ slot N p (values A Q) j := by
  obtain ⟨a,b⟩ := Prod.mk.inj e
  obtain ⟨g,t⟩ := Prod.mk.inj b
  rw [←a] at g
  have w : p i+M i ≤ p j := Nat.ModEq.add_le_of_lt g h
  unfold slot bill
  rw [←r]
  refine SigmaGaps.ordered ?_ ?_ ?_ t
  · exact (z.chain i).positive (by omega)
  · exact (z.chain i).mono (Nat.le_add_right _ _) (by omega)
  unfold start stop values
  rw [←(z.same i j r).1,←(z.same i j r).2]
  exact (z.chain i).mono w (by omega)

#print axioms Grid.inside
#print axioms Grid.listed
#print axioms Grid.disjoint
end
end SigmaRoute
