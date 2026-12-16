import SigmaTablesDescend

/-! Bounded-height elements and table entries are linearly disjoint over the bounded-height table entries. -/

namespace SigmaTables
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
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u} {I J R S : Type} {k m : ℕ}
variable {c : ℕ → J} {f : ℕ → R} {g : ℕ → S}

lemma independent {v : I → U u} (hv : ∀ i,v i∈lookup l plain)
    (d : LinearIndependent (constants l) v) :
    LinearIndependent (bounded l) v := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  rw [Fintype.linearIndependent_iff]
  intro b e i
  by_contra n
  let p := fun j => (b j : U u)
  have t : p i≠0 := fun h => n (Subtype.ext h)
  obtain ⟨y,m,f⟩ := descend (l:=l) (v:=v ∘ (Subtype.val : s → I))
    (x:=p) (fun j => hv _) (fun j => (b j).2) i t e
  exact m (Fintype.linearIndependent_iff.mp (d.comp _ Subtype.val_injective) y f i)

theorem disjoint (l : Tendsto N u atTop) :
    (bounded l).LinearDisjoint (localField l plain) := by
  let A := localField l plain
  let b := Module.Free.chooseBasis (constants l) A
  apply IntermediateField.LinearDisjoint.of_basis_right b
  refine independent (fun j => (b j).2) ?_
  exact b.linearIndependent.map' A.val.toLinearMap
    (LinearMap.ker_eq_bot.mpr A.val.injective)

theorem arbitrary {z : I → U u} (a : AlgebraicIndependent (constants l) z)
    (h : ∀ i,z i∈small (rate_top l)) :
    AlgebraicIndependent (lookup l plain) z :=
  (disjoint l).algebraicDisjoint.ai a h

#print axioms independent
#print axioms disjoint
#print axioms arbitrary
end
end SigmaTables
