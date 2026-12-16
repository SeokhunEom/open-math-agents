import SigmaSharpEscape

/-! Compactness gives one menu per level, with a common power saving for the exceptional inputs. -/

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
variable {I J K : Type} {V W : ℕ → Finset J} {f : ℕ → J}
variable {X : ℕ → I → Prop} {Y : I → K} {P : ℕ → I → J → Prop} {g : ℕ → I}

theorem menus [Countable I] [Nonempty I] (k : ℕ)
    (h : ∀ {u : Ultrafilter ℕ} {N : ℕ → ℕ} {g : ℕ → I},Tendsto N u atTop →
      Broad u N (Y ∘ g) → (∀ᶠ i in u,X (N i) (g i)) →
      ∃ (m : ℕ) (f : ℕ → J),Small u N plain f ∧ ∀ᶠ i in u,P m (g i) (f i)) :
    Covers k X Y P := by
  by_contra b
  obtain ⟨s,p⟩ := exists_surjective_nat (ℕ × I)
  let N := fun i => (s i).1
  let g := fun i => (s i).2
  have : (escape k X Y P N g).NeBot := escape_neBot p b
  let u := Ultrafilter.of (escape k X Y P N g)
  have get (Z : Set ℕ) (e : Z ∈ escape k X Y P N g) : Z∈u :=
    Ultrafilter.mem_coe.mp (Ultrafilter.of_le _ e)
  have l : Tendsto N u atTop := by
    apply tendsto_atTop.mpr
    intro n
    exact get {i | n≤N i} ⟨n,_,_,rare_empty,little_empty _,fun _ _ a _ _ => a⟩
  have d : Broad u N (Y ∘ g) := by
    intro n E e
    exact get {i | Y (g i)∉E (N i)} ⟨0,E,_,⟨n,e⟩,little_empty _,fun _ _ _ a _ => a⟩
  have t : ∀ᶠ i in u,X (N i) (g i) :=
    get _ ⟨0,_,_,rare_empty,little_empty _,fun _ a _ _ _ => a⟩
  obtain ⟨m,f,c,w⟩ := h l d t
  obtain ⟨V,v,q⟩ := little_list c k
  have a : ∀ᶠ i in u,∀ y∈V (N i),¬P m (g i) y :=
    get _ ⟨m,_,V,rare_empty,v,fun _ _ _ _ e y r => e y r m le_rfl⟩
  obtain ⟨i,z⟩ := (a.and (q.and w)).exists
  exact z.1 _ z.2.1 z.2.2

#print axioms menus
end
end SigmaSharp
