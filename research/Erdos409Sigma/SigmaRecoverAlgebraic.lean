import SigmaRecoverSample

/-! A nonzero algebraic function of a residue-transcendental parameter cannot vanish at the prime. -/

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

lemma term (x : U u) (p : Polynomial (constants l)) :
    aeval x p=x*aeval x p.divX+p.coeff 0 := by
  conv_lhs => rw [←X_mul_divX_add p]
  rw [map_add,map_mul,aeval_X,aeval_C]
  rfl

lemma algebraic_unit {F : IntermediateField (constants l) (U u)}
    (p : ∀ᶠ i in u,(z i).Prime) (k : ∀ y∈F,y∈place u z)
    (s : IsAlgebraic F x) (n : x≠0) :
    ¬zeroAt u z x := by
  rintro ⟨v,m,j⟩
  let g := minpoly F x
  have a : g.coeff 0≠0 := minpoly.coeff_zero_ne_zero s.isIntegral n
  have b : invertible u z (g.coeff 0 : U u) :=
    ⟨Subtype.coe_ne_coe.mpr a,k _ (g.coeff 0).property,k _ (inv_mem (g.coeff 0).property)⟩
  have t : x∈place u z := j.symm ▸ mul_mem (nat_place u z z) m
  have r := b.perturb p (mul_mem m (SigmaPlace.evaluate k t g.divX))
  have e : aeval x g=x*aeval x g.divX+g.coeff 0 := by
    conv_lhs => rw [←X_mul_divX_add g]
    rw [map_add,map_mul,aeval_X,aeval_C]
    rfl
  apply r.1
  rw [←mul_assoc,←j,←e]
  exact minpoly.aeval F x

#print axioms term
#print axioms algebraic_unit
end
end SigmaRecover
