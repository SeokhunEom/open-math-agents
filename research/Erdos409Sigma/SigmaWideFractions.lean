import SigmaWideSegment

/-! All scales are fractions in every chart and are algebraic over any one nonconstant scale. -/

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

lemma Track.prime_fraction (l : Tendsto N u atTop) (w : ℤ) (j : Bool) :
    pair u (t.A w) (t.Q w) j∈fractions l (t.A v) (t.Q v) := by
  apply SigmaLocalization.includes
  refine SigmaLocalization.chart_mem.mpr ⟨⟨t.inside v l w j,t.bounded w l j⟩,?_⟩
  cases j
  · exact SigmaTables.includes (nat_mem l _)
  exact SigmaTables.includes (nat_mem l _)

lemma Track.fraction (l : Tendsto N u atTop) (w : ℤ) :
    t.factor w l∈fractions l (t.A v) (t.Q v) :=
  (t.charts w l).scale (t.prime_fraction v l w true) (t.prime_fraction v l w false)
    (t.prime_fraction v l (w+1) false) (t.prime_fraction v l (w+2) false)

lemma Track.member (l : Tendsto N u atTop) (w : ℤ) :
    t.factor w l∈t.surface v l := by
  rw [←t.equal v l w]
  exact (t.charts w l).factor_mem

lemma Track.curve (l : Tendsto N u atTop) (w : ℤ) (h : t.factor v l∉constants l) :
    IsAlgebraic (adjoin (constants l) {t.factor v l}) (t.factor w l) :=
  SigmaBand.curve (t.charts v l).toWindow (t.member v l v) (t.member v l w) h
    (room t.width).2.1 (t.short v l) (t.short w l)

#print axioms Track.prime_fraction
#print axioms Track.fraction
#print axioms Track.member
#print axioms Track.curve
end
end SigmaWide
