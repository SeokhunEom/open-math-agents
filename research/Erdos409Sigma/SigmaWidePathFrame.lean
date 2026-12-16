import SigmaWidePathTrack

/-! Extract a separating window and its uniform derivation identities from four adjacent positions. -/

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

lemma indexed (A : ℤ → ℕ → ℕ) (j : ℤ) (k : ℕ) :
    atIndex (suffix A j) k=A (j+k) := rfl

lemma Track.window (l : Tendsto N u atTop) :
    ∃ D E : SigmaTables.Partial l,SigmaPlace.Window (t.A v) (t.Q v) (t.Q (v+1)) (t.A (v+1)) D E := by
  have h := (SigmaRecover.district (t.three v) (t.cap v) l).mono fun _ r => SigmaBranch.first r
  simpa only [indexed,Nat.cast_zero,add_zero,Nat.cast_one] using!
    SigmaPlace.window l h (t.pairs v)

lemma Track.free (l : Tendsto N u atTop) :
    AlgebraicIndependent (Tables l) (SigmaGenericPair.pair u (t.A v) (t.Q v)) := by
  obtain ⟨_,_,e⟩ := t.window v l
  exact e.free

lemma Track.nz : variableAt u (t.Q v) ≠ 0 := by
  apply SigmaPlace.prime_nz
  filter_upwards [t.chain v] with i h
  simpa [suffix] using (h.1.1 0 (by decide)).2.1

#print axioms indexed
#print axioms Track.window
#print axioms Track.free
#print axioms Track.nz
end
end SigmaWidePath
