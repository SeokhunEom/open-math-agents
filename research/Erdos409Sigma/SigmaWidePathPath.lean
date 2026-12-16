import SigmaWidePathSurfaces
import SigmaWidePathRules
import SigmaWidePathMotion
import SigmaWidePathExchange

/-! Apply the finite-equation and rational-rule criteria to the full two-sided path. -/

namespace SigmaWidePath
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
open SigmaCorrespondence (Triple Path)
open SigmaBranch (Form inputAt)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form} {f : ℕ → Rule}
variable (t : Track u N) (v : ℤ)

def Track.path (l : Tendsto N u atTop) : Path (constants l) where
  A i := variableAt u (t.A i)
  Q i := variableAt u (t.Q i)
  nz := t.nz
  step := by
    intro i
    obtain ⟨_,_,h⟩ := t.window i l
    exact SigmaBracketBound.step h.step
  motion := fun i => t.motion i l
  regular := by
    intro i
    obtain ⟨_,_,h⟩ := t.window i l
    exact ⟨SigmaPlace.place u (t.Q (i+1)),fun _ g => h.constant g,fun _ =>
      ⟨SigmaPlace.nat_place _ _ _,SigmaPlace.nat_place _ _ _⟩,h.avoid⟩

theorem Track.types (l : Tendsto N u atTop) : SigmaCorrespondence.Types (t.path l) := by
  obtain ⟨_,w,b⟩ := t.surfaces l
  obtain ⟨_,r,c⟩ := t.rules l
  exact SigmaCorrespondence.types (fun _ h => h.2) w r (fun i => t.free i l) b c

#print axioms Track.path
#print axioms Track.types
end
end SigmaWidePath
