import SigmaMenusEscape

/-! Any prediction on each broad sample determined by the level gives a bounded list on finite samples. -/

namespace SigmaMenus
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
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J K H : Type} {V W : ℕ → Finset J}
variable {X : ℕ → I → Prop} {Y : I → K} {P : ℕ → I → J → Prop} {g : ℕ → I}

theorem menus [Countable I] [Nonempty I]
    (h : ∀ {u : Ultrafilter ℕ} {N : ℕ → ℕ} {g : ℕ → I},Tendsto N u atTop →
      Broad u N (Y ∘ g) → (∀ᶠ i in u,X (N i) (g i)) →
      ∃ (m : ℕ) (f : ℕ → J),SigmaLabels.Known u N plain f ∧ ∀ᶠ i in u,P m (g i) (f i)) :
    Covers X Y P := by
  by_contra b
  obtain ⟨s,p⟩ := exists_surjective_nat (ℕ × I)
  let N := fun i => (s i).1
  let g := fun i => (s i).2
  have : (escape X Y P N g).NeBot := escape_neBot p b
  let u := Ultrafilter.of (escape X Y P N g)
  have get (Z : Set ℕ) (e : Z ∈ escape X Y P N g) : Z∈u :=
    Ultrafilter.mem_coe.mp (Ultrafilter.of_le _ e)
  have l : Tendsto N u atTop := by
    apply tendsto_atTop.mpr
    intro n
    exact get {i | n≤N i} ⟨n,_,_,rare_empty,empty,fun _ _ a _ _ => a⟩
  have d : Broad u N (Y ∘ g) := by
    intro n E e
    exact get {i | Y (g i)∉E (N i)} ⟨0,E,_,⟨n,e⟩,empty,fun _ _ _ a _ => a⟩
  have t : ∀ᶠ i in u,X (N i) (g i) :=
    get _ ⟨0,_,_,rare_empty,empty,fun _ a _ _ _ => a⟩
  obtain ⟨m,f,c,w⟩ := h l d t
  obtain ⟨B,e⟩ := c
  let V := fun n => ({B n ()} : Finset J)
  have v : Bounded V := ⟨1,by simp [V]⟩
  have q : ∀ᶠ i in u,f i∈V (N i) := e.mono fun _ t => mem_singleton.mpr t
  have a : ∀ᶠ i in u,∀ y∈V (N i),¬P m (g i) y :=
    get _ ⟨m,_,V,rare_empty,v,fun _ _ _ _ e y r => e y r m le_rfl⟩
  obtain ⟨i,z⟩ := (a.and (q.and w)).exists
  exact z.1 _ z.2.1 z.2.2

#print axioms menus
end
end SigmaMenus
