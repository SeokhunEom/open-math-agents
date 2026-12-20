import SigmaFoamRealize

/-! Bounded-degree evaluations commute with passage to the rational ultrapower. -/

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

lemma lifting (b : ∀ᶠ i in u,(F i).natDegree< k) (a : ℕ → ℕ) :
    liftQ u (fun i => (F i).eval (a i:ℚ))=
      ∑ j∈range k,liftQ u (fun i => (F i).coeff j)*(N u a)^j := by
  unfold N
  simp only [←map_pow,←map_mul,←map_sum]
  apply mk_eq_mk.mpr
  filter_upwards [b] with i e
  simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
  exact eval_eq_sum_range' e _

lemma Represents.evaluate (e : Represents f F) (a : ℕ → ℕ) :
    liftQ u (fun i => (F i).eval (a i:ℚ))=aeval (N u a) f := by
  obtain ⟨d,k⟩ := e.1
  let n := d+f.natDegree+1
  have m : ∀ᶠ i in u,(F i).natDegree< n := .of_forall fun i => by have := k i;unfold n;omega
  rw [lifting m,aeval_eq_sum_range' (show f.natDegree< n by unfold n;omega)]
  exact sum_congr rfl fun j _ => by rw [e.2,Algebra.smul_def]

#print axioms lifting
#print axioms Represents.evaluate
end
end SigmaFoam
