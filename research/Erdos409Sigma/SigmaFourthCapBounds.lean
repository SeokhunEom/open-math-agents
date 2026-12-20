import SigmaFourthCapRun

/-! Each track coordinate has bounded height and no base belongs to the constant field. -/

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

lemma primes {N a q : ℕ} (h : a.Prime ∧ q.Prime ∧ a*q^2≤N^5) :
    a≤N^5 ∧ q≤N^5 := by
  have t := h.1.pos
  have s := h.2.1.pos
  exact ⟨(Nat.le_mul_of_pos_right _ (by positivity)).trans h.2.2,
    (Nat.le_self_pow (by decide : 2≠0) _).trans
      ((Nat.le_mul_of_pos_left _ t).trans h.2.2)⟩

lemma Track.caps :
    ∀ᶠ i in u,t.A v i ≤ N i^5 ∧ t.Q v i ≤ N i^5 :=
  (t.single v).mono fun _ c => primes ⟨c.1,c.2.1,c.2.2.2.2.1⟩

lemma Track.bounded (l : Tendsto N u atTop) (j : Bool) :
    pair u (t.A v) (t.Q v) j∈SigmaTables.bounded l := by
  cases j
  · exact SigmaDouble.nat_small l ((t.caps v).mono fun _ h => h.2)
  exact SigmaDouble.nat_small l ((t.caps v).mono fun _ h => h.1)

lemma Track.nz : variableAt u (t.Q v) ≠0 :=
  SigmaPlace.prime_nz ((t.single v).mono fun _ h => h.2.1)

lemma Track.nonconstant (l : Tendsto N u atTop) : variableAt u (t.Q v)∉constants l := by
  obtain ⟨_,_,f⟩ := t.window (v-1) l
  rw [sub_add_cancel] at f
  exact fun h => SigmaPlace.no_inverse f.prime (f.constant_inv h)

#print axioms Track.caps
#print axioms Track.bounded
#print axioms Track.nz
#print axioms Track.nonconstant
end
end SigmaFourthCap
