import SigmaTrack3Rebase

/-! Verify motion and local separation at every position of the track. -/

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

include g

lemma Track.Full.motion : SigmaMatch3.Motion3 (constants l) (variableAt u (t.Q v))
    (variableAt u (t.A (v+1))) (variableAt u (t.Q (v+1)))
    (variableAt u (t.Q (v+2))) (variableAt u (t.Q (v+3))) := by
  have d : Limited u N (suffix t.A v) (suffix t.Q v) 1 := by
    simpa only [Limited,indexed,Nat.cast_one] using! t.cap (v+1)
  have h := SigmaTripleStep.flow (t.chain v) (t.pairs v) (t.limited v) d (t.start v l (g v))
  simp only [indexed,Nat.cast_zero,add_zero,Nat.cast_one,Nat.cast_ofNat] at h
  obtain ⟨P,b,r,q,s,e,n,k⟩ := h
  exact ⟨reverse_basis (t.step v) (t.last v (g v)),P,s,b,r,q,SigmaTables.initial l e,n,k⟩

lemma Track.Full.local_ring :
    (ringAt l).toSubring ≤ place u (t.Q (v+1)) :=
  fun _ h => table_mem (l:=l) ((t.step v).mono fun _ i => i.dst.qp)
    (fun b => g.nonconstant (v+1) (SigmaTables.read_base (t.step v) l b)) h

lemma Track.Full.separate :
    SigmaCorrespondence.Separates (constants l) (place u (t.Q (v+1)))
      (variableAt u (t.Q v)) (variableAt u (t.Q (v+1))) := by
  intro p n
  have h := SigmaResidue3.avoid (t.run (v-1) 3) (t.pairs (v-1)) (t.limited (v-1))
    (t.start (v-1) l (g (v-1))) p n
  simpa only [indexed,Nat.cast_one,Nat.cast_ofNat,sub_add_cancel,show v-1+2=v+1 by omega] using! h

#print axioms Track.Full.motion
#print axioms Track.Full.local_ring
#print axioms Track.Full.separate
end
end SigmaTrack3
