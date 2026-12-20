import SigmaFourthCapTrack

/-! Every prime pair on the track generates the same relative algebraic closure. -/

namespace SigmaFourthCap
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
open SigmaCapacity (Window level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)

abbrev Track.surface (l : Tendsto N u atTop) := SigmaSharp.belongs l (t.A v) (t.Q v)

lemma Track.independent (l : Tendsto N u atTop) :
    AlgebraicIndependent (constants l) (SigmaGenericPair.pair u (t.A v) (t.Q v)) := by
  exact SigmaTables.original (t.generic v l)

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

lemma Track.equal (l : Tendsto N u atTop) (w : ℤ) :
    t.surface w l=t.surface v l := by
  rcases le_total v w with b|b
  · exact t.same v l w b
  exact (t.same w l v b).symm

lemma Track.inside (l : Tendsto N u atTop) (w : ℤ) (j : Bool) :
    pair u (t.A w) (t.Q w) j∈t.surface v l := by
  rw [←t.equal v l w]
  exact SigmaSharp.source_mem l _ _ j

lemma Track.free (l : Tendsto N u atTop) :
    AlgebraicIndependent (Tables l) (pair u (t.A v) (t.Q v)) := by
  obtain ⟨_,_,e⟩ := t.window v l
  exact e.free

#print axioms Track.independent
#print axioms Track.exchange
#print axioms Track.equal
#print axioms Track.inside
#print axioms Track.free
end
end SigmaFourthCap
