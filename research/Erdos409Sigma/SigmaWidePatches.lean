import SigmaWideChart
import SigmaWideSegment

/-! The adjacent differential scale is the same relative area as in the arbitrary-window calculation. -/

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

def Track.patch (l : Tendsto N u atTop) : Patch (t.surface 0 l) (gap d e) where
  a := t.A v
  q := t.Q v
  r := t.Q (v+1)
  b := t.A (v+1)
  P := t.left v l
  Q := t.right v l
  window := (t.charts v l).toWindow
  cost := t.margins v l
  cell := t.equal 0 l v

lemma Track.ratio (l : Tendsto N u atTop) :
    (t.patch v l).ratio (t.patch (v+1) l)=t.factor v l := by
  change SigmaSharp.area (t.left v l) (t.right v l) (t.Q (v+1)) (t.A (v+1)) (t.Q (v+1))/variableAt u (t.Q (v+1+1))=_
  rw [show v+1+1=v+2 by omega]
  rfl

lemma Track.split (l : Tendsto N u atTop) (a : t.other l) :
    ∃ (i : ℤ) (x y w : U u), y∈t.ring l ∧ Other (t.patch i l) x y w := by
  obtain ⟨i,x,y,w,p,q,h,k,n,d₀,j⟩ := a
  have p₀ := chart_mem.mp (show x∈t.ring l from p)
  have q₀ := chart_mem.mp (show y∈t.ring l from q)
  exact ⟨i,x,y,w,q,p₀.1.1,q₀.1.1,p₀.2,q₀.2,k,n,d₀,h,j⟩

#print axioms Track.patch
#print axioms Track.ratio
#print axioms Track.split
end
end SigmaWide
