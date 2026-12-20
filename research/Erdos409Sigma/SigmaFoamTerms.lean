import SigmaGaleStart
import SigmaTideWhole

/-! Regularity of the constant coefficient follows from regularity of the value and all higher coefficients. -/

namespace SigmaFoam
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaGale (Axis AtMost evaluates)
open SigmaDenominators (regular mem_regular nat_mem)
open SigmaHeavy (Rough)
open SigmaIntegralPaths (Whole Models)
open Polynomial
variable {u : Ultrafilter ℕ} {V a q r x b m y z : ℕ → ℕ} {l : Tendsto V u atTop}
variable {P : Derivation ℚ (U u) (U u)}
variable {f : Polynomial (constantField l)} {W : U u} {k n d : ℕ}
variable {F G H : ℕ → ℚ[X]} {J : ℕ → ℤ[X]}

abbrev coeff (f : Polynomial (constantField l)) (j : ℕ) : U u :=
  algebraMap (constantField l) (U u) (f.coeff j)

lemma recover_zero (e : aeval (N u a) f∈regular l) (h : ∀ j,coeff f (j+1)∈regular l) :
    coeff f 0∈regular l := by
  rw [aeval_eq_sum_range,Finset.sum_range_succ'] at e
  have k : (∑ i ∈ range f.natDegree,f.coeff (i+1) • (N u a)^(i+1))∈regular l := by
    apply sum_mem
    intro i _
    rw [Algebra.smul_def]
    exact mul_mem (h i) (pow_mem (nat_mem l a) _)
  rw [pow_zero,Algebra.smul_def,mul_one] at e
  exact (add_mem_cancel_left k).mp e

lemma prior (e : ∀ j,coeff (derivative f) j∈regular l) (j : ℕ) :
    coeff f (j+1)∈regular l := by
  have k : ((j:U u)+1)⁻¹∈SigmaLookup.Base l :=
    inv_mem (add_mem (natCast_mem _ _) (one_mem _))
  have z := mul_mem (e j) ((regular l).algebraMap_mem ⟨_,k⟩)
  change coeff (derivative f) j*((j:U u)+1)⁻¹∈regular l at z
  have nz : (j:U u)+1≠0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [coeff,coeff_derivative,map_mul,map_add (algebraMap (constantField l) (U u)),map_natCast (algebraMap (constantField l) (U u)),map_one (algebraMap (constantField l) (U u)),mul_inv_cancel_right₀ nz] at z
  exact z

#print axioms coeff
#print axioms recover_zero
#print axioms prior
end
end SigmaFoam
