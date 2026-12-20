import SigmaWideAvailable
import SigmaHalfBandExchange
import SigmaHalfBandMultiple

/-! Use the common chart of bounded integral functions to detect alternative continuations. -/

namespace SigmaWide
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
open SigmaPlace (region Window)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaExtended (Route)
open SigmaLocalization (chart chart_mem)
open SigmaRelativeArea (Patch Other)
open SigmaExtended (Alternative)

abbrev Track.ring (l : Tendsto N u atTop) := chart l (t.A 0) (t.Q 0)
abbrev Track.other (l : Tendsto N u atTop) :=
  Alternative (constants l) (fun i => variableAt u (t.A i))
    (fun i => variableAt u (t.Q i)) (t.ring l).toSubring

lemma Track.integral (l : Tendsto N u atTop) (b : Bool) :
    pair u (t.A v) (t.Q v) b∈t.ring l := by
  refine chart_mem.mpr ⟨⟨t.inside 0 l v b,t.bounded v l b⟩,?_⟩
  cases b
  · exact SigmaTables.includes (nat_mem l _)
  exact SigmaTables.includes (nat_mem l _)

lemma Track.normal (l : Tendsto N u atTop) {x : U u} (g : x∈t.ring l) :
    x∈chart l (t.A v) (t.Q v) := by
  obtain ⟨⟨a,b⟩,d⟩ := chart_mem.mp g
  exact chart_mem.mpr ⟨⟨by change x∈t.surface v l;rw [t.equal 0 l v];exact a,b⟩,d⟩

#print axioms Track.integral
#print axioms Track.normal
end
end SigmaWide
