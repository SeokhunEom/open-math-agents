import SigmaFrameBase

/-! An extra independent constant keeps the two residue coordinates independent. -/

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

lemma free_graph (e : Window b r z c P₁ Q₁) (h : F≤constants l)
    (s : x∈constants l) (n : x≠0) (k : Transcendental F x) :
    Transcendental (adjoin F {x*variableAt u r}) (graph (variableAt u r)) := by
  intro w
  apply k
  apply isAlgebraic_iff_deriv_zero.mpr
  intro D
  let t := variableAt u r
  let E := lower h Q₁
  have u₀ : E t=1 := e.basis.2.2.2
  have s₀ : E x=0 := Q₁.map_algebraMap ⟨_,s⟩
  let B := D-(D (x*t)/x) • E
  have p : B (x*t)=0 := by
    change D (x*t)-D (x*t)/x*E (x*t)=0
    rw [Derivation.leibniz E,u₀,s₀,smul_zero,add_zero,smul_eq_mul,mul_one,
      div_mul_cancel₀ _ n,sub_self]
  have j : B (graph t)=0 := deriv_zero_of_isAlgebraic_adjoin w (by rintro _ rfl;exact p)
  have b : B t=0 := deriv_zero_of_isAlgebraic_adjoin (over_graph u r F)
    (by rintro _ rfl;exact j)
  have m : B x=D x := by
    simp only [B,Derivation.sub_apply,Derivation.smul_apply,s₀,smul_zero,sub_zero]
  rw [Derivation.leibniz,b,smul_zero,zero_add,m,smul_eq_mul] at p
  exact (mul_eq_zero.mp p).resolve_left (prime_nz (e.step.mono fun _ h => h.src.qp))

#print axioms free_graph
end
end SigmaFrame
