import SigmaSharpMenus

/-! A menu of bounded-degree rational functions for all but a power saving of initial pairs. -/

namespace SigmaSharp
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
variable {u : Ultrafilter ℕ} {N a q r z : ℕ → ℕ} {l : Tendsto N u atTop}
variable {k m n d j : ℕ}
open SigmaTables (Broad plain constants atIndex)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ} {x y : U u}

abbrev Row := (ℕ × ℕ) × ℕ × ℕ

def occurs (N : ℕ) (t : Row) := ∃ a q,Chain N 3 a q ∧
  (∀ j≤2,a j^9 ≤ N^10 ∧ q j^9 ≤ N^10) ∧ ((q 0,a 0),q 1,q 2) = t

def matchesRow (m : ℕ) (t : Row) (F : Rule) :=
  Fits m F ∧ Predicts F t.1.2 t.1.1 t.2.1 t.2.2

lemma coverage (k : ℕ) : Covers k occurs Prod.fst matchesRow := by
  apply menus
  intro u N g l d t
  choose! A Q s b e using fun i (p : occurs (N i) (g i)) => p
  have w : Broad u N (start Q A 0) := by
    intro h E p
    filter_upwards [d h E p,t] with i r v
    exact fun y => r (by rw [Function.comp_apply,←e i v];exact y)
  have n : ∀ j≤2,narrow u N A Q j := by
    intro j hj
    exact ⟨t.mono fun i v => ⟨((s i v).1 j (by omega)).1.pos,(b i v j hj).1⟩,
      t.mono fun i v => ⟨((s i v).1 j (by omega)).2.1.pos,(b i v j hj).2⟩⟩
  obtain ⟨m,f,c,r⟩ := predict l (t.mono fun i v => s i v) w n
  refine ⟨m,f,c,?_⟩
  filter_upwards [r,t] with i a v
  rw [←e i v]
  exact a

theorem rules (k : ℕ) :
    ∃ d : ℕ,0<d ∧ ∀ᶠ N : ℕ in atTop,∃ (E : Finset (ℕ × ℕ)) (V : Finset Rule),
      E.card^(d+1) ≤ N^d ∧ V.card^k ≤ N ∧
      ∀ a q,Chain N 3 a q → (∀ j≤2,a j^9 ≤ N^10 ∧ q j^9 ≤ N^10) →
        (q 0,a 0)∈E ∨ ∃ F∈V,Fits d F ∧ Predicts F (a 0) (q 0) (q 1) (q 2) := by
  obtain ⟨d,p,h⟩ := coverage k
  refine ⟨d,p,?_⟩
  filter_upwards [h] with N n
  obtain ⟨E,V,e,v,c⟩ := n
  refine ⟨E,V,e,v,?_⟩
  intro a q s l
  rcases c _ ⟨a,q,s,l,rfl⟩ with t|⟨F,t,m,w,b,z⟩
  · exact Or.inl t
  exact Or.inr ⟨F,t,b.up w,z⟩

#print axioms coverage
#print axioms rules
end
end SigmaSharp
