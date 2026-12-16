import SigmaSparseSimple

/-! Inside an input residue class, the residues of simple output roots contribute at most the degree many choices. -/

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
open SigmaLinear (Family slope)
open SigmaMoving (Regular polyAt Parameters)
open Polynomial
variable {u : Ultrafilter ℕ} {N x y r b p : ℕ → ℕ}
variable {c : ℕ → Tag} {n d m k : ℕ}
variable {J : Type} [DecidableEq J] {v : ℕ → J}

abbrev Part := Tag × ℕ × ℕ
def part (c : ℕ → Tag) (p x : ℕ → ℕ) (i : ℕ) : Part :=
  (c i,p i,x i%p i)

def Chart.good (a : Chart u N c x y) (i m : ℕ) :=
  Regular a.P (a.W (c i)) m (x i,y i)

def residues (Q : Family d) (W : ℤ → Fin d → ℤ) (m z : ℕ) : Finset ℕ :=
  if h : m.Prime then
    let _ : Fact m.Prime := ⟨h⟩
    (polyAt Q W m z).roots.toFinset.image ZMod.val
  else ∅

lemma residues_card (Q : Family d) (W : ℤ → Fin d → ℤ) (m z : ℕ) :
    (residues Q W m z).card ≤ Q.natDegree := by
  unfold residues
  split
  · rename_i h
    let _ : Fact m.Prime := ⟨h⟩
    exact card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans natDegree_map_le))
  simp

lemma residue_mem (Q : Family d) (W : ℤ → Fin d → ℤ) (w : Parameters W)
    (h : m.Prime) (a : Regular Q W m (n,k)) :
    k%m ∈ residues Q W m (n%m) := by
  let _ : Fact m.Prime := ⟨h⟩
  have t : (n:ZMod m)= ((n%m:ℕ):ZMod m) := by simp
  have e := a.root w t
  rw [residues,dite_eq_left h]
  exact mem_image.mpr ⟨_,e,ZMod.val_natCast _ _⟩

theorem Few.add_root (a : Chart u N c x y) (z : Few u N v)
    (g : J → Part) (h : ∀ i,g (v i)=part c p x i)
    (f : ∀ᶠ i in u,(p i).Prime ∧ a.good i (p i)) :
    Few u N (fun i => (v i,y i%p i)) := by
  let V := fun j => residues a.P (a.W (g j).1) (g j).2.1 (g j).2.2
  refine z.choose (F:=fun j => (V j).image fun k => (j,k)) (k:=a.P.natDegree) ?_
    (fun _ => card_image_le.trans (residues_card ..))
  filter_upwards [f] with i e
  apply mem_image_of_mem
  unfold V
  rw [h]
  exact residue_mem _ _ (a.param _) e.1 e.2

#print axioms residues_card
#print axioms residue_mem
#print axioms Few.add_root
end
end SigmaLabels
