import SigmaAffineCyclotomic

/-! The line calculation on a level of the middle state. -/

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

lemma homogeneous (f : Window a q r b P Q) (h : x∈belongs l a q) (n : x≠0)
    (c₁ : α∈constants l) (c₀ : γ∈constants l)
    (d : flow a q P Q x=(α*variableAt u q+γ)*x) :
    ∃ k i j : ℕ, k ≠ 0 ∧
      flow a q P Q (phi (variableAt u q)^i/(x^k*phi (variableAt u q)^j))=0 := by
  let F := stateField l b r
  let A : F := ⟨α,F.algebraMap_mem ⟨_,c₁⟩⟩
  let B : F := ⟨γ,F.algebraMap_mem ⟨_,c₀⟩⟩
  have t : along f (variableAt u q)=aeval (variableAt u q) (cyclo F) := by
    change flow a q P Q _=_
    rw [flow_q f]
    simp [cyclo,SigmaBranch.Φ]
  have v : Transcendental F (variableAt u q) := by
    intro k
    exact no_phi (variableAt u q) ((flow_q f).symm.trans (deriv_zero_of_isAlgebraic (along f) k))
  have a : along f x=aeval (variableAt u q) (C A*X+C B)*x := by
    rw [map_add,map_mul,aeval_X,aeval_C,aeval_C]
    exact d
  obtain ⟨p,w,s⟩ := irreducible F
  have j := SigmaSeparation.invariant t v p w s (plane_mem f h) n a
  simp only [cyclo,map_add,map_pow,aeval_X,map_one] at j
  exact j

#print axioms homogeneous
end
end SigmaAffine
