import SigmaWideEvaluate

/-! A nonzero state equation lifts to a nonzero equation in the prime coordinates. -/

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

lemma vanish (l : Tendsto N u atTop)
    (g : ∀ᶠ i in u,onForm d (p (N i)) (a i) (q i) (r i)) :
    transform (Tables l) (lift l p d) ≠ 0 ∧
      aeval ![variableAt u a,variableAt u q,variableAt u r] (transform (Tables l) (lift l p d))=0 := by
  refine ⟨fun h => nonzero l (g.mono fun _ v => ⟨v.1,v.2.1⟩)
    (SigmaConvert.inject _ (h.trans (map_zero _).symm)),?_⟩
  rw [SigmaConvert.convert_eval,evaluate l a q r (g.mono fun _ h => h.1)]
  exact mk_eq_zero.mpr (g.mono fun _ h => by rw [←aeval_eq_eval];exact h.2.2)

#print axioms vanish
end
end SigmaWide
