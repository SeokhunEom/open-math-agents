import SigmaTrack3Polynomial

/-! The lifted equation holds in the four prime coordinates. -/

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
variable {p : ℕ → Form}

lemma evaluate (l : Tendsto N u atTop) (a q r z : ℕ → ℕ)
    (s : ∀ᶠ i in u,p (N i)∈restrictDegree Idx ℚ d) :
    aeval (SigmaConvert3.arguments (variableAt u a) (variableAt u q) (variableAt u r) (variableAt u z)) (lift l p d) =
      liftQ u (fun i => eval (SigmaPaint.point (input (a i) (q i) (r i) (z i))) (p (N i))) := by
  let c := fun (t : Idx →₀ ℕ) i => (p (N i)).coeff t
  let x := fun (j : Idx) i => SigmaPaint.point (input (a i) (q i) (r i) (z i)) j
  let y := fun t : Idx →₀ ℕ => t.prod (fun j m => x j ^ m)
  have e : (fun j => liftQ u (x j))=SigmaConvert3.arguments (variableAt u a) (variableAt u q) (variableAt u r) (variableAt u z) := by
    funext j
    cases j with
    | none =>
      change variableAt u (fun i => a i*q i^2)=variableAt u a*variableAt u q^2
      exact SigmaStateRules.state_eq
    | some j => fin_cases j <;> rfl
  have h : liftQ u (∑ t∈exps (Idx) d,c t*y t) =
      liftQ u (fun i => eval (SigmaPaint.point (input (a i) (q i) (r i) (z i))) (p (N i))) := by
    rw [←sub_eq_zero,←map_sub]
    apply mk_eq_zero.mpr
    filter_upwards [s] with i hi
    rw [Pi.sub_apply,sub_eq_zero,Finset.sum_apply,←aeval_eq_eval]
    simpa only [Pi.mul_apply,c,y,Finsupp.prod,Finset.prod_apply,Pi.pow_apply,x]
      using expansion hi (SigmaPaint.point (input (a i) (q i) (r i) (z i)))
  rw [←h,←e,lift,map_sum,map_sum]
  apply sum_congr rfl
  intro t _
  rw [aeval_monomial]
  change liftQ u (c t)*_=_
  simp only [y,Finsupp.prod,map_mul,map_prod,map_pow]

lemma vanish (l : Tendsto N u atTop)
    (g : ∀ᶠ i in u,onForm d (p (N i)) (a i) (q i) (r i) (z i)) :
    transform (Tables l) (lift l p d) ≠ 0 ∧
      aeval ![variableAt u a,variableAt u q,variableAt u r,variableAt u z] (transform (Tables l) (lift l p d))=0 := by
  refine ⟨fun h => nonzero l (g.mono fun _ v => ⟨v.1,v.2.1⟩)
    (SigmaConvert3.inject _ (h.trans (map_zero _).symm)),?_⟩
  rw [SigmaConvert3.convert_eval,evaluate l a q r z (g.mono fun _ h => h.1)]
  exact mk_eq_zero.mpr (g.mono fun _ h => by rw [←aeval_eq_eval];exact h.2.2)

#print axioms evaluate
#print axioms vanish
end
end SigmaTrack3
