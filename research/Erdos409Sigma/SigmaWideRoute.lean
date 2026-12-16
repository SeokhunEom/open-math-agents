import SigmaWideFractions

/-! At all positions the arithmetic subrings and scale field meet the abstract recurrence hypotheses. -/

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

lemma Track.units (l : Tendsto N u atTop) (w : ℤ) (x : U u)
    (e : t.factor v l∉constants l) (k : IsAlgebraic (adjoin (constants l) {t.factor v l}) x) :
    x∈place u (t.Q (w+1)) :=
  SigmaBand.integral (t.charts w l).toWindow (t.margins w l).2 (t.sizes (w+1) l).2.2
    (t.charts (w+1) l).toWindow (t.margins (w+1) l).2 (t.sizes (w+1) l).2.1
    (t.bounded (w+1) l false) (t.fraction w l v) (t.member w l v) (t.member (w+1) l v)
    (room t.width).2.1 (t.short v l) e k

def Track.path (l : Tendsto N u atTop) : Route (constants l) where
  A i := variableAt u (t.A i)
  Q i := variableAt u (t.Q i)
  S i := t.factor i l
  T := (ringAt l).toSubring
  R i := place u (t.Q (i+1))
  nz := t.nz
  nonconstant := fun i => t.nonconstant i l
  scale := fun i => t.nonzero i l
  step := fun i => SigmaBracketBound.step (t.charts i l).step
  motion := by
    intro i
    have f := t.charts i l
    refine ⟨?_,t.left i l,t.right i l,
      ⟨f.basis.1,f.basis.2.1,f.basis.2.2.1,f.basis.2.2.2⟩,f.expression⟩
    rw [←SigmaTwoPartials.range]
    exact mem_acl.mp f.next
  base := fun _ h => (ringAt l).algebraMap_mem ⟨_,h⟩
  coords := fun _ => ⟨SigmaTables.includes (nat_mem l _),SigmaTables.includes (nat_mem l _)⟩
  rigid := fun i _ _ a b g k =>
    SigmaTableFactor.rigidity a b ((t.single i).mono fun _ v => v.1)
      ((t.single i).mono fun _ v => v.2.1) k g
  regular := fun i _ h => (t.charts i l).toWindow.ring h
  separate := fun i => (t.charts i l).toWindow.avoid
  curve := fun i j => t.curve i l j
  unit := fun i j => t.units i l j

lemma Track.types (l : Tendsto N u atTop) : SigmaExtended.Types (t.path l) := by
  obtain ⟨m,w,b⟩ := t.surfaces l
  exact SigmaEncoding.types (B:=t.table 0 l) (SigmaTables.plain_le l plain) w
    (fun i => t.free i l) b (fun i => t.common i l 0)

#print axioms Track.units
#print axioms Track.path
#print axioms Track.types
end
end SigmaWide
