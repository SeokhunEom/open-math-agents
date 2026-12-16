import SigmaPlaceEquations

/-! Encoding an integer polynomial with bounded degree and coefficients of polynomial height. -/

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

def residue (d k N : ℕ) (p : Fin (d+1) → ℤ) (_ q r : ℕ) :=
  p≠0 ∧ (∀ i,(p i).natAbs≤N^k) ∧ (r:ℤ) ∣ ∑ i,p i*(q:ℤ)^i.val

lemma coefficient (l : Tendsto N u atTop) {z : ℕ → ℤ}
    (s : Small u N plain z) (v : ∀ᶠ i in u,(z i).natAbs≤N i^k) :
    liftQ u (fun i => (z i:ℚ)) ∈ constants l := by
  refine SigmaTables.mem_constants.mpr ⟨?_,read_mk.mpr (s.map fun t => (t:ℚ))⟩
  apply mk_mem_bddHeight.mpr
  refine ⟨(k:ℝ),?_⟩
  filter_upwards [v,l.eventually (eventually_gt_atTop 0)] with i h p
  rw [height_intCast,Int.norm_eq_abs,rate,←Real.log_pow]
  apply Real.log_le_log (by positivity)
  apply max_le
  · exact_mod_cast Nat.one_le_pow k (N i) p
  · rw [←Int.cast_abs,←Nat.cast_natAbs]
    exact_mod_cast h

def poly {F : Type} [Field F] (v : Fin (d+1) → F) :=
  ∑ j,Polynomial.C (v j)*Polynomial.X^j.val

lemma poly_coeff {F : Type} [Field F] (v : Fin (d+1) → F) (j : Fin (d+1)) :
    (poly v).coeff j.val=v j := by
  rw [poly,finsetSum_coeff,sum_eq_single j]
  · simp
  · intro t _ n
    have e : j.val≠t.val := fun a => n (Fin.ext a.symm)
    simp [e]
  · simp

#print axioms coefficient
#print axioms poly_coeff
end
end SigmaPlace
