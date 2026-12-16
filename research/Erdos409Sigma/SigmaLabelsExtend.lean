import SigmaLabelsRelation

/-! A third transcendental coordinate would extend the independent pair. -/

namespace SigmaLabels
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
open SigmaGenericPair (variableAt)
open SigmaFrame SigmaSharp MvPolynomial SigmaPaint
variable {u : Ultrafilter ℕ} {N a q r z : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y : U u} {I J R S : Type} {d k m : ℕ}
variable {c : ℕ → J} {f : ℕ → R} {g : ℕ → S}
open SigmaTables (coords exps expansion witness)
variable {H : Type} [Fintype H] {v : ℕ → H → ℕ}
variable {F : Subfield (U u)} {P Q : SigmaTables.Partial l}

def input3 (a q r : ℕ) : Fin 3 → ℕ := ![a,q,r]

lemma extend (e : SigmaPlace.Window a q r z P Q) (h : F≤constants l)
    (t : Transcendental (firstTwo F a q) (variableAt u r)) :
    AlgebraicIndependent F (coords u (fun i => input3 (a i) (q i) (r i))) := by
  apply algebraicIndependent_iff_deriv.mpr
  intro v
  have k := (mt isAlgebraic_iff_deriv_zero.mpr t)
  push Not at k
  obtain ⟨D,n⟩ := k
  let E := D.restrictScalars F
  have i : E (variableAt u r)≠0 := n
  have b : E (variableAt u a)=0 :=
    D.map_algebraMap ⟨variableAt u a,subset_adjoin _ _ (by simp)⟩
  have p : E (variableAt u q)=0 :=
    D.map_algebraMap ⟨variableAt u q,subset_adjoin _ _ (by simp)⟩
  let T := v 0 • lower h P+v 1 • lower h Q
  let A := T+((v 2-T (variableAt u r))/E (variableAt u r)) • E
  have y := lower_axes e h
  refine ⟨A,?_⟩
  intro j
  fin_cases j
  · change A (variableAt u a)=v 0
    simp [A,T,y.pa,y.qa,b]
  · change A (variableAt u q)=v 1
    simp [A,T,y.pq,y.qq,p]
  change A (variableAt u r)=v 2
  simp only [A,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,div_mul_cancel₀ _ i]
  ring

#print axioms extend
end
end SigmaLabels
