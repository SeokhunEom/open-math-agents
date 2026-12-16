import SigmaLabelsDescend

/-! Eliminate the height restriction on the defining equation without changing the label. -/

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
open SigmaTables (Broad constants plain atIndex)
open SigmaGenericPair (variableAt)
open SigmaFrame SigmaSharp Polynomial
variable {u : Ultrafilter ℕ} {N a q r z : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y : U u} {I J R S : Type} {d k m : ℕ}
variable {c : ℕ → J} {f : ℕ → R} {g : ℕ → S}

lemma independent {v : I → U u} (hv : ∀ i,v i∈exactField u N c)
    (d : LinearIndependent (scalars l c) v) :
    LinearIndependent (bounded l c) v := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  rw [Fintype.linearIndependent_iff]
  intro b e i
  by_contra n
  let p := fun j => (b j : U u)
  have t : p i≠0 := fun h => n (Subtype.ext h)
  obtain ⟨y,m,f⟩ := descend (l:=l) (c:=c) (v:=v ∘ (Subtype.val : s → I))
    (x:=p) (fun j => hv _) (fun j => (b j).2) i t e
  exact m (Fintype.linearIndependent_iff.mp (d.comp _ Subtype.val_injective) y f i)

theorem disjoint (l : Tendsto N u atTop) (c : ℕ → J) :
    (bounded l c).LinearDisjoint (raw l c) := by
  let A := raw l c
  let b := Module.Free.chooseBasis (scalars l c) A
  apply IntermediateField.LinearDisjoint.of_basis_right b
  refine independent (fun j => (b j).2) ?_
  exact b.linearIndependent.map' A.val.toLinearMap
    (LinearMap.ker_eq_bot.mpr A.val.injective)

theorem arbitrary {z : I → U u} (a : AlgebraicIndependent (scalars l c) z)
    (h : ∀ i,z i∈small (rate_top l)) :
    AlgebraicIndependent (exactField u N c) z :=
  (disjoint l c).algebraicDisjoint.ai a h

#print axioms independent
#print axioms disjoint
#print axioms arbitrary
end
end SigmaLabels
