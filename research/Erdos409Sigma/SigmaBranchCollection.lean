import SigmaBranchLayer

/-! Two layers and five terminal coordinates together give independence over the full unlabelled table field. -/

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
open SigmaPlace
open Polynomial
variable {P₁ Q₁ : Partial l} {v g h : U u}
variable {K : Type} [Field K] {I : Type} [Fintype I]

abbrev Label (n : ℕ) := Normal n ⊕ Normal n ⊕ Fin 5

def collection (a q r b : K) (n : ℕ) : Label n → K :=
  layer a q r n (layer a q r n (points a q r b))

lemma collect_mem (f : Window a q r b P Q) (j : Label n) :
    collection (variableAt u a) (variableAt u q) (variableAt u r) (variableAt u b) n j ∈
      belongs l a q := by
  let S := belongs l a q
  have ma : variableAt u a ∈ S := source_mem l a q true
  have mq : variableAt u q ∈ S := source_mem l a q false
  have t (i : Normal n) : term (variableAt u a+1) (variableAt u q) i∈S :=
    mul_mem (pow_mem (add_mem ma (one_mem _)) _) (pow_mem mq _)
  rcases j with i|i|i
  · exact t i
  · exact mul_mem f.next (t i)
  apply mul_mem f.next
  apply mul_mem f.next
  fin_cases i
  · exact f.output
  · exact ma
  · exact mq
  · exact f.next
  exact one_mem _

lemma free (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    (s : ∀ᶠ i in u,(r i).Coprime (b i)) (n : ℕ) :
    LinearIndependent (lookup l plain)
      (collection (variableAt u a) (variableAt u q) (variableAt u r) (variableAt u b) n) := by
  apply SigmaTables.transport f.free (fun i => mem_acl.mp (collect_mem f i))
  have t := points_mem u a q r b
  exact layer_free f (layer_mem u a q r t n) (layer_free f t (point_free f e s) n) n

#print axioms collect_mem
#print axioms free
end
end SigmaBranch
