import SigmaAffineBarrier

/-! The surface field is algebraic over the state and the first base. -/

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

abbrev plane (l : Tendsto N u atTop) (b r q : ℕ → ℕ) :=
  adjoin (stateField l b r) {variableAt u q}

lemma plane_mem (f : Window a q r b P Q) (t : x∈belongs l a q) :
    IsAlgebraic (plane l b r q) x := by
  let G := (plane l b r q).restrictScalars (constants l)
  have u₀ : variableAt u q∈G := subset_adjoin (stateField l b r) _ (Set.mem_singleton _)
  have v₀ : variableAt u b*variableAt u r^2∈G :=
    (plane l b r q).algebraMap_mem ⟨_,subset_adjoin _ _ (Set.mem_singleton _)⟩
  have e : variableAt u a + 1 =
      (variableAt u b*variableAt u r^2+1)/phi (variableAt u q) := by
    rw [eq_div_iff (nonzero u q)]
    exact (SigmaBracketBound.step f.step).symm
  have y : variableAt u a∈G := by
    rw [eq_sub_of_add_eq e]
    exact sub_mem (div_mem (add_mem v₀ (one_mem G))
      (add_mem (add_mem (pow_mem u₀ _) u₀) (one_mem G))) (one_mem G)
  have j : x∈G.acl := acl_mono (under y u₀) t
  exact mem_acl.mp j

def along (f : Window a q r b P Q) :
    Derivation (stateField l b r) (U u) (U u) where
  toFun := flow a q P Q
  map_add' := map_add _
  map_smul' := by
    intro j x
    have s : flow a q P Q j.val=0 :=
      deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp ((stateField l b r).le_acl j.property))
        (by rintro _ rfl;exact still f)
    change flow a q P Q (j.val*x)=j.val*flow a q P Q x
    rw [Derivation.leibniz,s,smul_zero,add_zero,smul_eq_mul]
  map_one_eq_zero' := Derivation.map_one_eq_zero _
  leibniz' := Derivation.leibniz _

#print axioms plane_mem
end
end SigmaAffine
