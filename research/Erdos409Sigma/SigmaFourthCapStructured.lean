import SigmaFourthCapRoute
import SigmaFourthCapSpan

/-! The abstract height-controlled recurrence applies under the separate bounds on the two primes. -/

namespace SigmaFourthCap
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
open SigmaTables (exps expansion witness)
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaControlled (Route)

theorem Track.structured (l : Tendsto N u atTop) :
    SigmaControlled.Structured (t.path l) := by
  obtain ⟨W,h,k⟩ := t.space l
  refine ⟨⟨Module.finrank (constants l) W,?_⟩,t.types l⟩
  intro m
  exact ⟨-(m:ℤ),by omega,W,h,le_rfl,SigmaControlled.hull_le fun i _ _ => k i⟩

theorem Track.forward (l : Tendsto N u atTop) :
    ∃ m : ℕ,∃ c : Fin (m+1) → constants l,∀ i : ℕ,SigmaControlled.Both c (t.path l) i :=
  (t.structured l).forward

#print axioms Track.structured
#print axioms Track.forward
end
end SigmaFourthCap
