import SigmaAffinePair

/-! Linear independence of the three entries together with one. -/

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

def row4 {K : Type} [Field K] (x y w : K) (n : ℕ) : Fin 4 → K := ![x,1,y^n,w]

lemma independent (j : Walk a q r b z c P Q) (f : Window a q r b P Q)
    (e : Window b r z c P₁ Q₁) (m : Function.Commute P Q) {n : ℕ} (v : n≠0) :
    LinearIndependent (constants l) (row4 (variableAt u q) (variableAt u r)
      (variableAt u z) n) := by
  apply Fintype.linearIndependent_iff.mpr
  intro t h i
  have p : (t 0:U u)*variableAt u q+t 1+t 2*variableAt u r^n+t 3*variableAt u z=0 := by
    simpa [row4,Fin.sum_univ_succ,Algebra.smul_def,add_assoc] using! h
  have s : t 3=0 := by
    by_contra k
    let a := -(t 0)/t 3
    let b := -(t 2)/t 3
    let c := -(t 1)/t 3
    apply exclude j f e m a.property b.property c.property n
    have g : (t 3).val≠0 := Subtype.coe_ne_coe.mpr k
    change variableAt u z=(-(t 0).val/(t 3).val)*variableAt u q+
      (-(t 1).val/(t 3).val)+(-(t 2).val/(t 3).val)*variableAt u r^n
    field_simp
    linear_combination p
  simp only [s,Subfield.coe_zero,zero_mul,add_zero] at p
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v
  have w := left_pair f (t 0) (t 1) (t 2) n p
  fin_cases i
  · exact w.1
  · exact w.2.1
  · exact w.2.2
  exact s

#print axioms independent
end
end SigmaAffine
