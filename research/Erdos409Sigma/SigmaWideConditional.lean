import SigmaWidePatches
import SigmaWideFractions

/-! One branching point makes all nonconstant scales algebraic over each other. -/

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

lemma Track.algebraic (l : Tendsto N u atTop) {i : ℤ} {x y w : U u}
    (h : Other (t.patch i l) x y w) :
    IsAlgebraic (adjoin (constants l) {y}) (t.factor v l) := by
  rw [←t.ratio v l]
  exact h.all _ _ (by unfold gap;positivity) (room t.width).1 (room t.width).2.1

lemma Track.swap (l : Tendsto N u atTop) {i : ℤ} {x y w : U u}
    (h : Other (t.patch i l) x y w) (b : t.factor v l∉constants l) :
    IsAlgebraic (adjoin (constants l) {t.factor v l}) y :=
  SigmaHalfBand.reverse (t.charts 0 l).toWindow (t.member 0 l v) h.yL b (t.algebraic v l h)

lemma Track.curve (l : Tendsto N u atTop) (a : t.other l) (w : ℤ)
    (b : t.factor v l∉constants l) :
    IsAlgebraic (adjoin (constants l) {t.factor v l}) (t.factor w l) := by
  obtain ⟨i,x,y,t₀,_,h⟩ := t.split l a
  exact SigmaHalfBand.compose (t.swap v l h b) (t.algebraic w l h)

#print axioms Track.algebraic
#print axioms Track.swap
#print axioms Track.curve
end
end SigmaWide
