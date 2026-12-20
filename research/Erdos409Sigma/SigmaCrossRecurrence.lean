import SigmaCrossCheck

/-! The two-sided word is a controlled route with finitely many types at each length. -/

namespace SigmaCrossPath
open SigmaCross (SmallChain independent budget scope room)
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
open SigmaLocalization (chart chart_mem)
open SigmaPackBox (Low Fit)

def Track.path (l : Tendsto N u atTop) : Route (constants l) where
  A i := variableAt u (t.A i)
  Q i := variableAt u (t.Q i)
  T := (t.ring l).toSubring
  Low := Low u t.box
  Fit := Fit u t.box (level e N)
  nz := t.nz
  step i := t.edge i l
  base := fun _ h => (t.ring l).algebraMap_mem ⟨_,h⟩
  coords := fun i => ⟨t.integral i l true,t.integral i l false⟩
  low i := t.low i l
  limit := SigmaPackBox.limited l (by unfold SigmaCapacity.length;have := t.width;omega : SigmaCapacity.length e≠0) (t.bound_box l)
  check := fun _ f _ _ c h _ _ _ _ a b g d m n o r _ y s z =>
    t.check l f c h a b g d m n o r y s z

lemma Track.types (l : Tendsto N u atTop) : SigmaControlled.Types (t.path l) := by
  obtain ⟨m,w,b⟩ := t.surfaces l
  exact SigmaControlledEncoding.types (B:=t.table 0 l) (SigmaTables.plain_le l plain) w
    (fun i => t.free i l) b (fun i => t.common i l 0)

#print axioms Track.types
end
end SigmaCrossPath

/-! The abstract height-controlled recurrence applies under the adjacent cofactor bound. -/

namespace SigmaCrossPath
open SigmaCross (SmallChain independent budget scope room)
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
end SigmaCrossPath
