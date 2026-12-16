import SigmaWidePathFrame

/-! Adjacent pairs generate the same relative algebraic closure over the small table field. -/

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

abbrev Track.surface (l : Tendsto N u atTop) := SigmaSharp.belongs l (t.A v) (t.Q v)

lemma Track.independent (l : Tendsto N u atTop) :
    AlgebraicIndependent (constants l) (SigmaGenericPair.pair u (t.A v) (t.Q v)) := by
  have e := SigmaSharp.independent l (t.three v) (t.pairs v) (j:=0) (by decide) (t.cap v _ (by decide))
  unfold SigmaSharp.Independent at e
  simpa only [indexed,Nat.cast_zero,add_zero] using e

lemma Track.exchange (l : Tendsto N u atTop) :
    t.surface (v+1) l=t.surface v l := by
  obtain ⟨_,_,h⟩ := t.window v l
  apply SigmaSurfaceRank.exchange (t.independent (v+1) l)
  intro i
  cases i
  · exact h.next
  exact h.output

lemma Track.same (l : Tendsto N u atTop) (w : ℤ) (a : v ≤ w) :
    t.surface w l=t.surface v l := by
  have h (k : ℕ) : t.surface (v+k) l=t.surface v l := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,←add_assoc,t.exchange _ l,ih]
  simpa only [show v+((w-v).toNat : ℤ)=w by omega] using h (w-v).toNat

#print axioms Track.independent
#print axioms Track.exchange
#print axioms Track.same
end
end SigmaWidePath
