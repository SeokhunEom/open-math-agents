import SigmaStripFailure

/-! All samples of short chains at a given level can use the same exceptional set and the same narrow set. -/

namespace SigmaStripCover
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
open SigmaStrip (Probe complexity Pass)
open SigmaStripSample (Spread)
open SigmaGenericPair (Diffuse)
open SigmaSieve (Chain)

variable {n m d b e k w : ℕ} {E F : Finset Pair} {V W : Set Pair}
variable {X Y : Set ℕ} {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}
variable {j : ℕ}
open SigmaStripSample (Row Data)
open SigmaFrameSample (Visit)
variable {B : ℕ → ℕ}

lemma Uncovered.spread (h : Uncovered u N Q A) (k : j≤3)
    (f : ∀ i,(q i,a i)=(Q j i,A j i) ∨ (q i,a i)=(A j i,Q j i)) :
    Spread u N q a := by
  by_contra b
  obtain ⟨X,m,d,w⟩ := confined b
  apply h _ m
  refine ⟨d,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n p
  refine ⟨∅,_,by simp,w n p,?_⟩
  intro i hi eq
  refine ⟨j,k,Or.inr ?_⟩
  exact (f i).imp (fun e => ⟨i,hi,eq,e⟩) (fun e => ⟨i,hi,eq,e⟩)

def Windows (B N : ℕ → ℕ) (Q A : ℕ → ℕ → ℕ) (X : Set ℕ) :=
  ∀ i∈X,∀ j≤3, Visit (B (N i)) (N i) (Q j i) (A j i) (Q (j+1) i) (A (j+1) i)
    (Q (j+2) i) (A (j+2) i) (Q (j+3) i) (A (j+3) i)

theorem system (p : SigmaEnvelope.Cap B) (h : Windows B N Q A X) : Cheap N Q A X := by
  by_contra z
  obtain ⟨u,v,l,g⟩ := sample z
  have t (j) (k : j≤3) :
      Row u B N (Q j) (A j) (Q (j+1)) (A (j+1)) (Q (j+2)) (A (j+2)) (Q (j+3)) (A (j+3)) :=
    ⟨Filter.Eventually.mono (Ultrafilter.mem_coe.mpr v) (fun i b => h i b j k),
      g.diffuse k,g.spread k (fun _ => Or.inl rfl),g.spread k (fun _ => Or.inr rfl)⟩
  exact SigmaStripSample.impossible l p (t 0 (by decide)) (t 1 (by decide))
    (t 2 (by decide)) (t 3 (by decide))

#print axioms Uncovered.spread
#print axioms system
end
end SigmaStripCover
