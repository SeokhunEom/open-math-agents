import SigmaWidePathLift
import SigmaWidePathSelect

/-! A bounded-degree equation with level-dependent coefficients evaluates in the table field. -/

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

lemma evaluate (l : Tendsto N u atTop) (a q r : ℕ → ℕ)
    (s : ∀ᶠ i in u,(p (N i)).totalDegree ≤ d) :
    aeval ![variableAt u a,variableAt u q,variableAt u r] (lift l p d) =
      liftQ u (fun i => eval (inputAt (a i) (q i) (r i)) (p (N i))) := by
  let c := fun (t : Fin 3 →₀ ℕ) i => (p (N i)).coeff t
  let x := fun (j : Fin 3) i => inputAt (a i) (q i) (r i) j
  let y := fun t : Fin 3 →₀ ℕ => t.prod (fun j m => x j ^ m)
  have e : (fun j => liftQ u (x j))=![variableAt u a,variableAt u q,variableAt u r] := by
    funext j
    fin_cases j <;> rfl
  have h : liftQ u (∑ t∈exps (Fin 3) d,c t*y t) =
      liftQ u (fun i => eval (inputAt (a i) (q i) (r i)) (p (N i))) := by
    rw [←sub_eq_zero,←map_sub]
    apply mk_eq_zero.mpr
    filter_upwards [s] with i hi
    rw [Pi.sub_apply,sub_eq_zero,Finset.sum_apply,←aeval_eq_eval]
    simpa only [Pi.mul_apply,c,y,Finsupp.prod,Finset.prod_apply,Pi.pow_apply,x]
      using expansion (bound hi) (inputAt (a i) (q i) (r i))
  rw [←h,←e,lift,map_sum,map_sum]
  apply sum_congr rfl
  intro t _
  rw [aeval_monomial]
  change liftQ u (c t)*_=_
  simp only [y,Finsupp.prod,map_mul,map_prod,map_pow]

#print axioms evaluate
end
end SigmaWidePath
