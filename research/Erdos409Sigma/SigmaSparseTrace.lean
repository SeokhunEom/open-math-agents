import SigmaSparseRoots

/-! Agreement of the cell label and the two residues lifts the entire sequence to integer polynomial congruences. -/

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

lemma cast_equal (h : n%m=k%m) : (n:ZMod m)=(k:ZMod m) := by
  rw [show (n:ZMod m)= ((n%m:ℕ):ZMod m) by simp,h]
  simp

theorem Chart.lift (a : Chart u N c x y) (f : ℕ → ℕ) (h : m.Prime)
    (e : ∀ j,a.good (f j) m)
    (s : ∀ j,c (f j)=c (f 0))
    (q : ∀ j,x (f j)%m=x (f 0)%m)
    (t : ∀ j,y (f j)%m=y (f 0)%m) :
    SigmaArc.Trace m (fun j => (x (f j):ℤ)) (fun j => (y (f j):ℤ)) := by
  let _ : Fact m.Prime := ⟨h⟩
  let W := a.W (c (f 0))
  let z := x (f 0)
  have w : Parameters W := a.param _
  have r : ∀ j,Regular a.P W m (x (f j),y (f j)) := by
    intro j
    have b := e j
    rw [Chart.good,s] at b
    exact b
  let T := fun j => (x (f j):ℤ)
  exact SigmaArc.implicit_trace (W:=fun j => W (T j)) a.P (w.trace m T)
    (fun i => (W z i:ZMod m)) (y (f 0))
    (fun j => w.same (cast_equal (q j))) (fun j => by simpa using cast_equal (t j))
    (fun j => (r j).eq) ((r 0).simple w (x:=z) rfl).2

abbrev Marks := ((Part × ℕ) × ℕ) × ℕ

def mark (c : ℕ → Tag) (p x y r b : ℕ → ℕ) (i : ℕ) : Marks :=
  (((part c p x i,y i%p i),r i%p i),b i%p i)

def Valid (A : Chart u N c x y) (R : Chart u N c x r) (B : Chart u N c x b)
    (i m : ℕ) := m.Prime ∧ A.good i m ∧ R.good i m ∧ B.good i m

set_option maxHeartbeats 800000 in
theorem Few.marked (A : Chart u N c x y) (R : Chart u N c x r) (B : Chart u N c x b)
    (s : Few u N (part c p x)) (e : ∀ᶠ i in u,Valid A R B i (p i)) :
    Few u N (mark c p x y r b) := by
  have f := Few.add_root (p:=p) A s id (fun _ => rfl) (e.mono fun _ h => ⟨h.1,h.2.1⟩)
  have g := Few.add_root (p:=p) R f Prod.fst (fun _ => rfl) (e.mono fun _ h => ⟨h.1,h.2.2.1⟩)
  have w := Few.add_root (p:=p) B g (fun j => j.1.1) (fun _ => rfl) (e.mono fun _ h => ⟨h.1,h.2.2.2⟩)
  unfold mark Marks
  convert w using 1

#print axioms cast_equal
#print axioms Chart.lift
#print axioms Few.marked
end
end SigmaLabels
