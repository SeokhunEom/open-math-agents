import SigmaWidePathFrame

/-! Consecutive triples have nonzero proportional flows with constants in the small table field. -/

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

lemma motion {x : ℕ → ℕ} {D E : SigmaTables.Partial l}
    (w : SigmaSharp.Walk a q r b z x D E)
    (g : AlgebraicIndependent (constants l) (SigmaGenericPair.pair u b r)) :
    SigmaCorrespondence.Motion (constants l) (variableAt u a) (variableAt u q)
      (variableAt u r) (variableAt u z) := by
  refine ⟨?_,D,E,_,⟨w.basis.1,w.basis.2.1,w.basis.2.2.1,w.basis.2.2.2⟩,
    w.constant_factor,w.nonzero g,w.expression⟩
  rw [←SigmaTwoPartials.range]
  exact mem_acl.mp w.next

lemma Track.motion (l : Tendsto N u atTop) :
    SigmaCorrespondence.Motion (constants l) (variableAt u (t.A v)) (variableAt u (t.Q v))
      (variableAt u (t.Q (v+1))) (variableAt u (t.Q (v+2))) := by
  have s := t.three v
  have d := t.pairs v
  have n := t.cap v
  have g := SigmaSharp.independent l s d (j:=0) (by decide) (n _ (by decide))
  have h := SigmaSharp.independent l s d (j:=1) (by decide) (n _ (by decide))
  obtain ⟨P,Q,f,_⟩ := SigmaTables.axes_exist g
  have y := SigmaSharp.walk s d g h (fun j p => (n j p).1) (fun j p => (n j p).2) f
  simpa only [indexed,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero] using
    SigmaWidePath.motion y h

#print axioms motion
#print axioms Track.motion
end
end SigmaWidePath
