import SigmaPlaceCoefficients

/-! A polynomial remains nonzero in the limit and its evaluation commutes with passage to the ultrafield. -/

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
open Polynomial

variable {p : ℕ → Fin (d+1) → ℤ} {v : Fin (d+1) → constants l}

lemma live (t : ∀ᶠ i in u,p i ≠ 0)
    (e : ∀ j,(v j : U u)=liftQ u (fun i => (p i j:ℚ))) : poly v≠0 := by
  intro b
  have h : ∀ᶠ i in u,∀ j,p i j=0 := by
    apply eventually_all.mpr
    intro j
    have a : v j=0 := by rw [←poly_coeff v j,b,coeff_zero]
    have z : liftQ u (fun i => (p i j:ℚ)) = 0 := by rw [←e j,a];rfl
    filter_upwards [mk_eq_zero.mp z] with i hi
    exact_mod_cast hi
  obtain ⟨i,n,r⟩ := (t.and h).exists
  exact n (funext r)

lemma transfer (q : ℕ → ℕ)
    (e : ∀ j,(v j : U u)=liftQ u (fun i => (p i j:ℚ))) :
    aeval (variableAt u q) (poly v)=liftQ u (fun i => ((∑ j,p i j*(q i:ℤ)^j.val:ℤ):ℚ)) := by
  let c := fun j i => (p i j:ℚ)
  let y := fun i => (q i:ℚ)
  have g : (fun i => ((∑ j,p i j*(q i:ℤ)^j.val:ℤ):ℚ)) =
      ∑ j,c j*y^j.val := by
    funext i
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,c,y,Finset.sum_apply,
      Pi.mul_apply,Pi.pow_apply]
  rw [g]
  simp only [poly,map_sum,map_mul,aeval_C,aeval_X,map_pow]
  apply sum_congr rfl
  intro j _
  change (v j : U u)*_ = liftQ u (fun i => (p i j:ℚ))*_
  rw [e j]
  rfl

#print axioms live
#print axioms transfer
end
end SigmaPlace
