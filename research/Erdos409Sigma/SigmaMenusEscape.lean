import SigmaLabelsPredicted

/-! Compactness for uniformly bounded lists with power-saving exceptions. -/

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

def Bounded (V : ℕ → Finset J) := ∃ d : ℕ,∀ n,(V n).card≤d

lemma empty : Bounded (fun _ => (∅:Finset J)) := ⟨0,by simp⟩

lemma Bounded.union (v : Bounded V) (w : Bounded W) :
    Bounded (fun n => V n ∪ W n) := by
  obtain ⟨d,p⟩ := v
  obtain ⟨e,q⟩ := w
  exact ⟨d+e,fun n => card_union_le _ _ |>.trans (Nat.add_le_add (p n) (q n))⟩

def coversAt (d n : ℕ) (S : I → Prop) (Y : I → K) (P : ℕ → I → J → Prop) :=
  ∃ (E : Finset K) (V : Finset J),E.card^(d+1)≤n^d ∧ V.card ≤ d ∧
    ∀ t,S t → Y t ∈ E ∨ ∃ y∈V,∃ m≤d,P m t y

def Covers (X : ℕ → I → Prop) (Y : I → K) (P : ℕ → I → J → Prop) :=
  ∃ d : ℕ,0<d ∧ ∀ᶠ n : ℕ in atTop,coversAt d n (X n) Y P

def escape (X : ℕ → I → Prop) (Y : I → K) (P : ℕ → I → J → Prop)
    (N : ℕ → ℕ) (g : ℕ → I) : Filter ℕ where
  sets := {Z | ∃ (D : ℕ) (E : ℕ → Finset K) (V : ℕ → Finset J),
    RareList E ∧ Bounded V ∧ ∀ i,X (N i) (g i) → D≤N i → Y (g i)∉E (N i) →
      (∀ y∈V (N i),∀ m≤D,¬P m (g i) y) → i∈Z}
  univ_sets := ⟨0,_,_,rare_empty,empty,fun _ _ _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro U T ⟨D,E,V,e,v,h⟩ b
    exact ⟨D,E,V,e,v,fun i s l p q => b (h i s l p q)⟩
  inter_sets := by
    rintro U T ⟨D,E,V,e,v,h⟩ ⟨C,F,W,f,w,t⟩
    refine ⟨max D C,_,_,e.union f,v.union w,?_⟩
    intro i s l p q
    exact ⟨h i s (le_of_max_le_left l) (fun a => p (mem_union_left _ a))
      (fun y a m b => q y (mem_union_left _ a) m (b.trans (le_max_left _ _))),
      t i s (le_of_max_le_right l) (fun a => p (mem_union_right _ a))
      (fun y a m b => q y (mem_union_right _ a) m (b.trans (le_max_right _ _)))⟩

lemma escape_neBot (a : Function.Surjective (fun i => (N i,g i))) (b : ¬ Covers X Y P) :
    (escape X Y P N g).NeBot := by
  rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
  rintro ⟨D,E,V,⟨e,t⟩,⟨t₀,v⟩,q⟩
  apply b
  let d := D+e+t₀+1
  refine ⟨d,by dsimp [d];omega,?_⟩
  filter_upwards [t,eventually_ge_atTop d] with n h l
  refine ⟨E n,V n,SigmaPrefixList.relax (m:=e+1) (k:=d+1)
    (by dsimp [d] at l;omega) (by dsimp [d];omega) h (by omega),(v n).trans (by dsimp [d];omega),?_⟩
  intro z s
  by_contra! r
  obtain ⟨i,hi⟩ := a (n,z)
  have u : N i = n := congrArg Prod.fst hi
  have w : g i = z := congrArg Prod.snd hi
  apply q i
  · rwa [u,w]
  · rw [u];dsimp [d] at l;omega
  · rw [u,w];exact r.1
  rw [u,w]
  exact fun y j m p => r.2 y j m (by dsimp [d];omega)

#print axioms empty
#print axioms Bounded.union
#print axioms escape_neBot
end
end SigmaMenus
