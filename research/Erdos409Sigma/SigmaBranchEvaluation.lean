import SigmaBranchRepresentation

/-! The test polynomials agree with the independent collection on prime transitions. -/

namespace SigmaBranch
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
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}
open MvPolynomial SigmaPlace

def inputAt (a q r : ℕ) : Fin 3 → ℚ := ![(a:ℚ),(q:ℚ),(r:ℚ)]

lemma eval_basis (s : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i)) (j : Label 3) :
    liftQ u (fun i => eval (inputAt (a i) (q i) (r i)) (generators j)) =
      collection (variableAt u a) (variableAt u q) (variableAt u r) (variableAt u b) 3 j := by
  rw [←SigmaLookup.eval_transfer]
  let x := variableAt u a
  let y := variableAt u q
  let z := variableAt u r
  have e : (fun j => liftQ u (fun i => inputAt (a i) (q i) (r i) j))=![x,y,z] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  rcases j with j|j|j
  · simp [generators,initial,X₀,X₁,collection,layer,term,x,y]
  · simp [generators,initial,X₀,X₁,X₂,collection,layer,term,x,y,z]
  fin_cases j <;> simp [generators,tail,X₀,X₁,X₂,collection,layer,points,Φ,x,y,z]
  · linear_combination -(SigmaBracketBound.step s)
  all_goals ring

lemma eval_vector {p : Form} (s : p.totalDegree≤3) (x : Fin 3 → ℚ) :
    ∑ j,vector p j*eval x (generators j)=eval x p := by
  have v := congrArg (eval x) (represent s)
  simpa only [map_sum,Algebra.smul_def,map_mul,algebraMap_eq,eval_C] using v

#print axioms eval_basis
#print axioms eval_vector
end
end SigmaBranch
