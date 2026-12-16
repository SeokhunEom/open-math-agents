import SigmaPlaceSetup

/-! Multiplication by an element outside the coordinate field doubles the independent family. -/

namespace SigmaPlace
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
open SigmaTables (exps coords)
open MvPolynomial
variable {I : Type} [Fintype I]

def liftFamily {K : Type} [Field K] (w : K) (v : I → K) (j : Bool × I) :=
  (if j.1 then w else 1)*v j.2

lemma extend_free {F : IntermediateField (constants l) (U u)} {v : I → U u}
    (h : LinearIndependent (constants l) v) (d : ∀ i,v i∈F) (n : w∉F) :
    LinearIndependent (constants l) (liftFamily w v) := by
  rw [Fintype.linearIndependent_iff]
  intro c t
  let s := fun k => ∑ j,c (k,j) • v j
  have m (k) : s k∈F := F.sum_mem fun j _ =>
    F.smul_mem (d j)
  have e : w*s true + s false=0 := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool] at t
    simp only [s,Finset.mul_sum,Algebra.smul_def]
    simpa only [liftFamily,↓reduceIte,Bool.false_eq_true,one_mul,Algebra.smul_def,
      mul_left_comm w] using t
  have r : s true=0 := by
    by_contra g
    apply n
    rw [(eq_div_iff g).mpr (eq_neg_of_add_eq_zero_left e)]
    exact div_mem (neg_mem (m false)) (m true)
  rw [r,mul_zero,zero_add] at e
  rintro ⟨b,j⟩
  cases b
  · exact Fintype.linearIndependent_iff.mp h (fun i => c (false,i)) e j
  exact Fintype.linearIndependent_iff.mp h (fun i => c (true,i)) r j

#print axioms extend_free
end
end SigmaPlace
