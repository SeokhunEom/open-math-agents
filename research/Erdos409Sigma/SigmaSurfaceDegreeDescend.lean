import SigmaTiltSupport

/-! Descend a dependence to the relatively algebraically closed coefficient field of a prescribed equation. -/

namespace SigmaSurfaceDegree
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
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaCell (Budget Framed Scale plus rem quot)
open SigmaLinear (residue reduce_pair Batch)
variable {b z d₀ : ℕ → ℕ}
open SigmaSharp (near)
variable {M : ℕ}
variable {R S : ℕ → ℕ → Prop}
open SigmaTables (Partial)
open SigmaSharp (Walk belongs)
open SigmaGenericPair (pair)
variable {P Q : Partial l} {A T : ℕ → ℕ → ℕ}
set_option exponentiation.threshold 1100
open SigmaCertificates (base height_bound)
open SigmaPlaneDet (columns Room room)
variable {L : Fin 18 → ℕ → ℕ}
open SigmaTilt (entry Form put Plane inflate)
variable {F : Subfield (U u)}
open SigmaLabels (Known scalars le_tables)
open SigmaFrame (firstTwo)
open SigmaTilt (Power weight)
variable {Z : Finset Power}

lemma descend_columns [Fintype I] {v : I → U u}
    (s : Small u N plain c) (a₀ : AlgebraicIndependent (constants l) (pair u a q))
    (h : ∀ i,v i ∈ (firstTwo (scalars l c) a q).acl)
    (t : LinearIndependent (scalars l c) v) :
    LinearIndependent (constants l) v := by
  let B := (constants l).toIntermediateField (K:=scalars l c) fun x => le_tables s x.2
  change AlgebraicIndependent B (pair u a q) at a₀
  change LinearIndependent B v
  have j := IntermediateField.AlgebraicDisjoint.of_ai a₀ le_rfl
  apply j.li_of_li_alg _ (fun i => by rw [SigmaTwoPartials.range];exact h i)
  rw [Fintype.linearIndependent_iff]
  intro b e i
  let p : I → scalars l c := fun t => ⟨_,SigmaLabels.closed _
    (mem_algebraicClosure_iff.mp (b t).property.2)⟩
  have k : ∑ t,p t • v t=0 := e
  have hp := congrArg Subtype.val (Fintype.linearIndependent_iff.mp t _ k i)
  exact Subtype.ext hp

#print axioms descend_columns
end
end SigmaSurfaceDegree
