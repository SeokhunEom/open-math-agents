import SigmaSparseStart

/-! Choose a single polynomial per label from a bounded local cover, with a common degree bound. -/

namespace SigmaLabels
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
open SigmaStrip (Wide Probe Pass complexity Weights)
open SigmaGenericPair (atPoint)
variable {u : Ultrafilter ℕ} {N x y : ℕ → ℕ}
variable {J K : Type} {c : ℕ → J} {e d : ℕ}

lemma slot [Nonempty K] (S : J → Finset K) (P : ℕ → K → Prop)
    (h : ∀ᶠ i in u,(S (c i)).card≤d ∧ ∃ t∈S (c i),P i t) :
    ∃ f : J → K,∀ᶠ i in u, P i (f (c i)) := by
  let pick (j : J) (b : Fin d) :=
    if w : b.val < (S j).card then ((S j).equivFin.symm ⟨_,w⟩).val else Classical.arbitrary K
  have a : ∀ᶠ i in u,∃ b : Fin d,P i (pick (c i) b) := by
    filter_upwards [h] with i z
    obtain ⟨g,t,b,p⟩ := z
    let v := (S (c i)).equivFin ⟨t,b⟩
    refine ⟨⟨v.val,v.isLt.trans_le g⟩,?_⟩
    simpa [pick,v] using p
  obtain ⟨b,g⟩ := Ultrafilter.eventually_exists_iff.mp a
  exact ⟨fun j => pick j b,g⟩

def On (u : Ultrafilter ℕ) (c : ℕ → J) (x y : ℕ → ℕ) :=
  ∃ n,∃ f : J → Weights n,∀ᶠ i in u,f (c i) ≠ 0 ∧ atPoint (f (c i)) (x i,y i)=0

def cuts (x y : ℕ) (t : Probe Unit) := t.2 ()≠0 ∧ atPoint (t.2 ()) (x,y)=0

lemma pick (s : J → Finset (Probe Unit))
    (b : ∀ j,complexity (s j)≤ d) (h : ∀ᶠ i in u,¬Pass (s (c i)) () (x i) (y i)) :
    On u c x y := by
  let : Nonempty (Probe Unit) := ⟨⟨0,fun _ => 0⟩⟩
  have z : ∀ᶠ i in u,(s (c i)).card≤d ∧ ∃ t∈s (c i), t.1<d ∧ cuts (x i) (y i) t := by
    filter_upwards [h] with i e
    unfold Pass at e
    push Not at e
    obtain ⟨t,k,a,r⟩ := e
    have g := b (c i)
    have f := single_le_sum (f:=fun j : Probe Unit => j.1+1)
      (fun j _ => Nat.zero_le _) k
    refine ⟨le_trans ?_ g,_,k,f.trans g,a,r⟩
    rw [card_eq_sum_ones,complexity]
    exact sum_le_sum (s:=s (c i)) (f:=fun _ => 1) (g:=fun j => j.1+1)
      (fun _ _ => Nat.succ_pos _)
  obtain ⟨f,v⟩ := slot s (fun i t => t.1<d ∧ cuts (x i) (y i) t) z
  have w : ∀ᶠ i in u,∃ n : Fin d,(f (c i)).1=n.val :=
    v.mono fun _ e => ⟨⟨_,e.1⟩,rfl⟩
  obtain ⟨n,a⟩ := Ultrafilter.eventually_exists_iff.mp w
  let g : J → Weights n.val := fun j =>
    if t : (f j).1=n.val then t ▸ (f j).2 () else 0
  refine ⟨n.val,g,?_⟩
  filter_upwards [a,v] with i b t
  unfold g
  rw [dite_eq_left b]
  have r : ∀ k : ℕ,∀ e : (f (c i)).1=k,∀ y' : Weights (f (c i)).1,
      y'≠0 → atPoint y' (x i,y i)=0 → (e ▸ y' : Weights k) ≠ 0 ∧ atPoint (e ▸ y' : Weights k) (x i,y i)=0 := by
    rintro _ rfl y' u' v'
    exact ⟨u',v'⟩
  exact r _ b _ t.2.1 t.2.2

#print axioms slot
#print axioms pick
end
end SigmaLabels
