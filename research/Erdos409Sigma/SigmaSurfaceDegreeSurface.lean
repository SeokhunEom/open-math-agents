import SigmaSurfaceDegreeDirection

/-! A primitive relation of total degree at most seventeen on every broad sample. -/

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

theorem surface (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (T i)) (d : Broad u N (start T A 0))
    (n : ∀ j≤2,narrow u N A T j) :
    ∃ p : Form (constants l),p≠0 ∧ put (algebraMap (constants l) (U u))
      (pair u (atIndex A 0) (atIndex T 0)) (variableAt u (atIndex T 1)) p=0 ∧
      (inflate p).natDegree ≤ 17 := by
  have g := SigmaSharp.independent l s d (j:=0) (by decide) (n _ (by decide))
  have h := SigmaSharp.independent l s d (j:=1) (by decide) (n _ (by decide))
  obtain ⟨P,Q,f,_⟩ := SigmaTables.axes_exist g
  have y := SigmaSharp.walk s d g h (fun j p => (n j p).1) (fun j p => (n j p).2) f
  refine SigmaTilt.bounded _ _ _ ?_ (direction (room l s d n) (n 1 (by decide)).2 y.next)
  intro p e
  apply g
  rw [map_zero]
  exact e

#print axioms surface
end
end SigmaSurfaceDegree
