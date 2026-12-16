import SigmaLogarithmIndependent

/-! A logarithmic derivative with a primitive on the same surface must vanish. -/

namespace SigmaLogarithm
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
open SigmaRecover (motion weight)

lemma kill (p : P (variableAt u q)=0) (h : x∈axis l q) : P x=0 := by
  exact deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp ((axis l q).le_acl h))
    (by rintro _ rfl;exact p)

def overAxis (p : P (variableAt u q)=0) : Derivation (axis l q) (U u) (U u) where
  toFun := P
  map_add' := map_add P
  map_smul' := by
    intro a x
    change P (a.val*x)=a.val*P x
    rw [Derivation.leibniz,kill p a.property,smul_zero,add_zero,smul_eq_mul]
  map_one_eq_zero' := P.map_one_eq_zero
  leibniz' := P.leibniz

lemma no_primitive (f : Window a q r b P Q) (u₁ : x∈belongs l a q) (u₂ : y∈belongs l a q)
    (b : x≠0) (j : P x≠0) (p : P y=P x/x) : False := by
  let d := (x/P x) • overAxis (show P (variableAt u q)=0 from f.basis.2.1)
  have g : d x=x := div_mul_cancel₀ _ j
  have t : d y=1 := by
    change x/P x*P y=1
    rw [p]
    field_simp
  obtain ⟨E,e⟩ := algebraicIndependent_iff_deriv.mp (independent g t b)
    (fun i => if i then (0:U u) else 1)
  let D : Partial l := E.restrictScalars (constants l)
  have m : D x=0 := e true
  have n : D y=1 := e false
  have r : D (variableAt u q)=0 :=
    E.map_algebraMap ⟨_,subset_adjoin (constants l) _ (Set.mem_singleton _)⟩
  rw [coordinates f.basis u₁ D,r,zero_mul,add_zero] at m
  have z := (mul_eq_zero.mp m).resolve_right j
  rw [coordinates f.basis u₂ D,r,z,zero_mul,zero_mul,add_zero] at n
  exact zero_ne_one n

#print axioms kill
#print axioms overAxis
#print axioms no_primitive
end
end SigmaLogarithm
