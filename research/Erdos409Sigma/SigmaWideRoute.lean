import SigmaWideConditional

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
open SigmaLocalization (fractions chart_mem)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaExtended (Route)


lemma Track.units (l : Tendsto N u atTop) (a : t.other l) (w : ℤ) (x : U u)
    (_e : t.factor v l∉constants l) (k : IsAlgebraic (adjoin (constants l) {t.factor v l}) x) :
    x∈place u (t.Q (w+1)) := by
  obtain ⟨i,z,y,m,p,h⟩ := t.split l a
  have d := (t.patch i l).window
  have v₁ := SigmaAlternate.exception d (t.margins i l) (by exact (t.patch i l).mem.mpr h.xL)
    ((t.patch i l).mem.mpr h.yL) h.xT h.yT (by unfold gap;positivity) (room t.width).1
    h.scale h.nz h.diff h.var h.eq
  exact SigmaHalfBand.multiple (t.charts w l).toWindow (t.margins w l) (room t.width).1
    (t.sizes (w+1) l).2.2 (t.charts (w+1) l).toWindow (t.margins (w+1) l)
    (t.sizes (w+1) l).2.1 (t.bounded (w+1) l false)
    (SigmaLocalization.includes (t.normal w l p)) (chart_mem.mp (t.normal w l p)).1.1
    (chart_mem.mp (t.normal (w+1) l p)).1.1 (room t.width).2.1 v₁ h.var
    (SigmaHalfBand.compose (t.algebraic v l h) k)

def Track.path (l : Tendsto N u atTop) : Route (constants l) where
  A i := variableAt u (t.A i)
  Q i := variableAt u (t.Q i)
  S i := t.factor i l
  T := (t.ring l).toSubring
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
  base := fun _ h => (t.ring l).algebraMap_mem ⟨_,h⟩
  coords := fun i => ⟨t.integral i l true,t.integral i l false⟩
  rigid := fun i _ _ a b g k =>
    SigmaTableFactor.rigidity (l:=l) a.2 b.2 ((t.single i).mono fun _ v => v.1)
      ((t.single i).mono fun _ v => v.2.1) k g
  regular := fun i _ h => (t.charts i l).toWindow.ring h.2
  separate := fun i => (t.charts i l).toWindow.avoid
  curve := fun a i j => t.curve i l a j
  unit := fun a i j => t.units i l a j

lemma Track.types (l : Tendsto N u atTop) : SigmaExtended.Types (t.path l) := by
  obtain ⟨m,w,b⟩ := t.surfaces l
  exact SigmaEncoding.types (B:=t.table 0 l) (SigmaTables.plain_le l plain) w
    (fun i => t.free i l) b (fun i => t.common i l 0)

#print axioms Track.units
#print axioms Track.path
#print axioms Track.types
end
end SigmaWide
