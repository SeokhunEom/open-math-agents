import SigmaFrameIntegral

/-! Lifting rational functions with residue-transcendental argument. -/

namespace SigmaFrame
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
variable {B : Type} [Field B] [Algebra B (U u)]

lemma lift (e : Window b r z c P₁ Q₁)
    (s : ∀ t : B,algebraMap B (U u) t∈axis l r)
    (m : x∈place u z) (j : y∈axis l r) (h : zeroAt u z (x-y)) (a : Transcendental B y) :
    ∀ w∈adjoin B {x},w∈place u z := by
  intro w hw
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff _ _).mp hw
  by_cases v : q=0
  · rw [v,map_zero,div_zero];exact zero_mem _
  have d : aeval y q ∈axis l r := by
    clear v hw
    induction q using Polynomial.induction_on' with
    | add _ _ a b => rw [map_add];exact add_mem a b
    | monomial i t =>
      rw [aeval_monomial];exact mul_mem (s _) (pow_mem j _)
  have u₀ : invertible u z (aeval y q) :=
    ⟨fun k => a ⟨q,v,k⟩,e.line d,e.line (inv_mem d)⟩
  obtain ⟨t,i,k⟩ := poly_close (fun b => e.line (s b)) m (e.line j) h q
  rw [div_eq_mul_inv,sub_eq_iff_eq_add.mp k]
  exact mul_mem (poly_mem (fun b => e.line (s b)) p m) (u₀.perturb e.prime i).2.2

lemma survives {G : IntermediateField B (U u)}
    (p : ∀ᶠ i in u,(z i).Prime) (s : ∀ t∈G,t∈place u z)
    (a : IsAlgebraic G x) (n : x≠0) : ¬zeroAt u z x := by
  rintro ⟨v,m,j⟩
  let g := minpoly G x
  have a₀ : g.coeff 0≠0 := minpoly.coeff_zero_ne_zero a.isIntegral n
  have b : invertible u z (g.coeff 0 : U u) :=
    ⟨Subtype.coe_ne_coe.mpr a₀,s _ (g.coeff 0).property,s _ (inv_mem (g.coeff 0).property)⟩
  have t : x∈place u z := j.symm ▸ mul_mem (nat_place u z z) m
  have r := b.perturb p (mul_mem m (poly_mem (fun b : G => s _ b.property) g.divX t))
  have e : aeval x g=x*aeval x g.divX+g.coeff 0 := by
    conv_lhs => rw [←X_mul_divX_add g]
    rw [map_add,map_mul,aeval_X,aeval_C]
    rfl
  apply r.1
  rw [←mul_assoc,←j,←e]
  exact minpoly.aeval G x

#print axioms lift
#print axioms survives
end
end SigmaFrame
