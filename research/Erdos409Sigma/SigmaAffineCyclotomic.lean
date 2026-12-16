import SigmaAffineCoordinates

/-! The quadratic velocity has no root in the rational ultrafield. -/

namespace SigmaAffine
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaPlace
open Polynomial
variable {P₁ Q₁ : Partial l} {v g h : U u}
open SigmaBranch (flow flow_a flow_q zeroAt clear_third contains)
open SigmaRecover
variable {α β γ : U u}

lemma no_phi (x : U u) : phi x≠0 := by
  have g : liftQ u (phi x.rep)≠0 := by
    apply mk_ne_zero.mpr
    filter_upwards with i
    change (x.rep i)^2+x.rep i+1≠0
    nlinarith [sq_nonneg (2*x.rep i+1)]
  simp only [phi,map_add,map_pow,map_one,mk_rep] at g
  exact g

def cyclo (K : Type) [Field K] : Polynomial K := X^2+X+1

lemma irreducible (F : IntermediateField (constants l) (U u)) :
    Irreducible (cyclo F) ∧ (cyclo F).Monic ∧ 0<(cyclo F).degree := by
  have h : (cyclo F).natDegree=2 := by unfold cyclo;compute_degree!
  refine ⟨irreducible_of_degree_le_three_of_not_isRoot (by rw [h];decide) ?_,?_,?_⟩
  · intro t m
    apply no_phi t.val
    rw [IsRoot.def] at m
    simp only [cyclo,eval_add,eval_pow,eval_X,eval_one] at m
    exact congrArg Subtype.val m
  · rw [Monic,leadingCoeff,h]
    simp [cyclo,coeff_X_pow,coeff_X,coeff_one]
  rw [degree_eq_natDegree (by intro w;simp [w] at h),h]
  decide

#print axioms no_phi
#print axioms irreducible
end
end SigmaAffine
