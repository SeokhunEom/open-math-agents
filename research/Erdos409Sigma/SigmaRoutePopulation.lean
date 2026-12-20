import SigmaRouteSlow

/-! The entire short horizon gives one instance of the exclusion theorem. -/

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

lemma Grid.source (z : Grid u N p d A Q) (e : 0< d) :
    Source u N d (shifted A p) (shifted Q p) := by
  refine ⟨e,z.wide,?_⟩
  intro t
  let S := fun i => t.val i+2
  have h : Dash u N S := (show Dash u N t.val from t.property).add
    (SigmaRange.const z.pop.top 2) z.pop.top
  filter_upwards [z.inside h,z.slow h (.of_forall fun _ => by dsimp [S];omega)] with i r g
  dsimp [S] at r
  constructor
  · intro j b
    obtain ⟨a,q,x,f,_,_,v⟩ := (z.chain i).1 (p i+j) (by omega)
    obtain ⟨c,y⟩ := (z.chain i).avoid (j:=p i+j) (Nat.le_add_right _ _)
      (show p i+j< p i+(t.val i+2) by omega) r g
    exact ⟨a,q,x,f,c,y,v⟩
  intro j b
  simp only [shifted,←Nat.add_assoc]
  exact (z.chain i).2 (p i+j) (by omega)

lemma Grid.returns (z : Grid u N p d A Q) :
    SigmaRepeat.Returns u N (shifted A p) (shifted Q p) := by
  apply z.pop.returns
  intro i j h e a k
  obtain ⟨s,t⟩ := z.same j i e
  simp only [shifted,s,t,a,add_assoc,add_comm h k,and_self]

theorem Grid.impossible (z : Grid u N p d A Q) (e : 0< d) : False :=
  (z.source e).impossible z.pop.top z.returns

#print axioms Grid.source
#print axioms Grid.returns
#print axioms Grid.impossible
end
end SigmaRoute
