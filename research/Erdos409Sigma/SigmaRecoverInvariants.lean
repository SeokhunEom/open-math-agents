import SigmaRecoverState

/-! The first integrals of the derivation on our surface are algebraic over the middle state. -/

namespace SigmaRecover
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

lemma still (f : Window a q r b P Q) :
    flow a q P Q (variableAt u b*variableAt u r^2)=0 := by
  rw [eq_sub_of_add_eq (SigmaBracketBound.step f.step)]
  simp only [pow_two,map_add,map_sub,Derivation.leibniz,smul_eq_mul,flow_a f,flow_q f,
    Derivation.map_one_eq_zero,SigmaBranch.Φ]
  ring

lemma algebraic (f : Window a q r b P Q)
    (s : x∈belongs l a q) (g : flow a q P Q x=0) :
    IsAlgebraic (stateField l b r) x := by
  apply isAlgebraic_iff_deriv_zero.mpr
  intro d
  let A := variableAt u a
  let Y := variableAt u q
  let E : Partial l := d.restrictScalars (constants l)
  let D := E-(E Y/phi Y) • flow a q P Q
  have p : E (variableAt u b*variableAt u r^2)=0 :=
    d.map_algebraMap ⟨_,subset_adjoin (constants l) _ (Set.mem_singleton _)⟩
  have m : D (variableAt u b*variableAt u r^2)=0 := by
    simp only [D,Derivation.sub_apply,p,Derivation.smul_apply,still f,smul_zero,sub_zero]
  have n : D Y=0 := by
    have h : flow a q P Q Y=phi Y := flow_q f
    simp only [D,Derivation.sub_apply,Derivation.smul_apply,h,smul_eq_mul,
      div_mul_cancel₀ _ (show phi Y≠0 from nonzero u q),sub_self]
  have k : D A=0 := by
    apply (mul_eq_zero.mp (show phi Y*D A=0 from ?_)).resolve_left (nonzero u q)
    rw [eq_sub_of_add_eq (SigmaBracketBound.step f.step)] at m
    change D ((A+1)*phi Y-1)=0 at m
    unfold phi at m ⊢
    simpa only [pow_two,map_add,map_sub,Derivation.leibniz,smul_eq_mul,n,
      Derivation.map_one_eq_zero,mul_zero,add_zero,zero_add,sub_zero] using m
  have h : D x=0 := by
    apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp s)
    rintro _ ⟨i,rfl⟩
    cases i
    · exact n
    exact k
  change E x=0
  simpa only [D,Derivation.sub_apply,Derivation.smul_apply,g,smul_zero,sub_zero] using h

#print axioms still
#print axioms algebraic
end
end SigmaRecover
