import SigmaTrack3Tables
import SigmaTrack3Arithmetic

/-! The arithmetic data satisfy all the local hypotheses and give finite matching types. -/

namespace SigmaTrack3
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
open SigmaCoding3 (Quad)
open SigmaWidePath (Tables suffix indexed select)
open SigmaConvert3 (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
open SigmaTripleStep (space chart Free Independent Cap Limited)
open SigmaJac3 (triple)
open SigmaTables (coords)
open SigmaThreeMin (Step)
variable {v w : ℤ}
open SigmaPlace (prime_nz place table_mem)
open SigmaTables (ringAt)
variable {t : Track u N} (g : t.Full l) (v : ℤ)

def Track.Full.path (g : t.Full l) : SigmaMatch3.Route (constants l) where
  A i := variableAt u (t.A i)
  Q i := variableAt u (t.Q i)
  T := (ringAt l).toSubring
  R i := place u (t.Q (i+1))
  nz := fun i => prime_nz ((t.step i).mono fun _ h => h.src.qp)
  nonconstant := g.nonconstant
  step := fun i => SigmaBracketBound.step (t.step i)
  motion := g.motion
  base := fun _ h => (ringAt l).algebraMap_mem ⟨_,h⟩
  coords := fun _ => ⟨SigmaTables.includes (l:=l) (nat_mem l _),SigmaTables.includes (l:=l) (nat_mem l _)⟩
  rigid := fun i _ _ a b g k =>
    SigmaTableFactor.rigidity (l:=l) a b ((t.step i).mono fun _ h => h.src.ap)
      ((t.step i).mono fun _ h => h.src.qp) k g
  regular := g.local_ring
  separate := g.separate

include g

lemma Track.Full.types : SigmaMatch3.Types g.path := by
  obtain ⟨m,w,b⟩ := t.surfaces l
  have h (i : ℤ) : SigmaCoding3.axis g.path i=t.triad i := by
    funext j
    fin_cases j <;> rfl
  exact SigmaCoding3.types (B:=t.table 0 l) (SigmaTables.plain_le l plain) w
    (fun i => by rw [h];exact g.ai i) b (fun i => by rw [h];exact g.common i 0)

#print axioms Track.Full.types
end
end SigmaTrack3
