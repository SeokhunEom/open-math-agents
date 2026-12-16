import SigmaMenusEquations

/-! The initial state together with two successive bases as differential coordinates. -/

namespace SigmaStateRules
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
open SigmaCofactor (start forward shift)
open SigmaSieve (Chain)
open SigmaPlace (Window window)
open SigmaRecover (small_base)
variable {A T : ℕ → ℕ → ℕ}
open SigmaLabels

def input (a q r : ℕ) : Option (Fin 2) → ℕ
  | none => a*q^2
  | some j => ![q,r] j

lemma state_eq : variableAt u (fun i => a i*q i^2)=variableAt u a*variableAt u q^2 := by
  simp only [variableAt,Nat.cast_mul,Nat.cast_pow]
  change liftQ u ((fun i => (a i:ℚ))*(fun i => (q i:ℚ))^2)=_
  rw [map_mul,map_pow]

lemma independent (e : Window a q r z P Q) (h : F≤constants l)
    (t : Transcendental (firstTwo F a q) (variableAt u r)) :
    AlgebraicIndependent F (coords u (fun i => input (a i) (q i) (r i))) := by
  apply algebraicIndependent_iff_deriv.mpr
  intro v
  let x := variableAt u a
  let y := variableAt u q
  have n : y≠0 := SigmaPlace.prime_nz (e.step.mono fun _ s => s.src.qp)
  let w := (v none - x*(2*y*v (some 0)))/y^2
  obtain ⟨D,p⟩ := algebraicIndependent_iff_deriv.mp (extend e h t)
    ![w,v (some 0),v (some 1)]
  refine ⟨D,?_⟩
  rintro (_|j)
  · change D (variableAt u (fun i => a i*q i^2))=v none
    rw [state_eq]
    have g : D x = w := p 0
    have k : D y = v (some 0) := p 1
    change D (x*y^2) = _
    simp only [pow_two,Derivation.leibniz,g,k,smul_eq_mul,w]
    field_simp
    ring
  fin_cases j
  · exact p 1
  exact p 2

#print axioms state_eq
#print axioms independent
end
end SigmaStateRules
