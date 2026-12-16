import SigmaFrameClosure

/-! The new state and the scaled next base both belong to the smaller field. -/

namespace SigmaFrame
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
variable {B : Type} [Field B] [Algebra B (U u)]
variable {F : Subfield (U u)}

lemma outputs (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    (h : F≤constants l) (s : IsAlgebraic (firstTwo F a q) (variableAt u r))
    (j : Walk a q r b z c P Q) :
    variableAt u c*variableAt u z^2∈three F a q r ∧
    factor P Q r b z*variableAt u z∈three F a q r := by
  obtain ⟨a₀,q₀,r₀⟩ : variableAt u a∈three F a q r ∧
      variableAt u q∈three F a q r ∧ variableAt u r∈three F a q r :=
    ⟨subset_adjoin _ _ (by simp),subset_adjoin _ _ (by simp),(three_mem _ _ _ _).2⟩
  have b₀ : variableAt u b∈three F a q r := by
    rw [(eq_div_iff (pow_ne_zero 2 (prime_nz f.prime))).mpr
      (eq_sub_of_add_eq (SigmaBracketBound.step f.step))]
    exact div_mem (sub_mem (mul_mem (add_mem a₀ (one_mem _))
      (add_mem (add_mem (pow_mem q₀ _) q₀) (one_mem _))) (one_mem _)) (pow_mem r₀ _)
  constructor
  · rw [eq_sub_of_add_eq (SigmaBracketBound.step e.step)]
    exact sub_mem (mul_mem (add_mem b₀ (one_mem _))
      (add_mem (add_mem (pow_mem r₀ _) r₀) (one_mem _))) (one_mem _)
  rw [mul_comm,j.multiply]
  exact bracket f h s b₀ r₀

#print axioms outputs
end
end SigmaFrame
