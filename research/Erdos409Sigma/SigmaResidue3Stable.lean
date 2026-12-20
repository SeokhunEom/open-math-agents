import SigmaResidue3Unit

/-! Carry divisibility through the table ring under a tangent derivative. -/

namespace SigmaResidue3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaVolume3 (field cube Good Dual Works Rule plot dets)
open SigmaThreeMin (Step)
open SigmaLocal3 (Valid Mode input stage slope price gross score)
open SigmaCorrespondence (phi)
open SigmaBorder (High Scale Order)
open SigmaPlace (prime_nz)
open SigmaExcess (den_eq)
variable {a q r b z c t : ℕ → ℕ} {D : Fin 3 → Partial l} {X : Fin 3 → U u}
variable {x y w Y : U u} {k K : ℕ} {ε α β γ : ℝ}
open SigmaTables (atIndex record)
open SigmaSieve (Chain)
open SigmaCofactor (shift start forward)
open SigmaJac3 (triple Context bracket ok ahead)
variable {A R : ℕ → ℕ → ℕ} {m j : ℕ}
open Polynomial
open SigmaTables (ringAt)
open SigmaPlace (place no_inverse fall_mem fall_table table_mem clear_table oust table_eval)
variable {P : Partial l}


variable (f : Test a q r z P)
include f


lemma Test.table (s : x∈field l (triple a q r)) (h : x∈ringAt l) :
    P x∈place u z := by
  obtain ⟨t,g,n,k⟩ := clear_table h
  have j : t∈field l (triple a q r) :=
    (field l (triple a q r)).algebraMap_mem ⟨_,g⟩
  have v := f.good _ (mul_mem j s) k
  have m : P t=0 := P.map_algebraMap ⟨_,g⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,m,mul_zero,add_zero] at v
  simpa only [inv_mul_cancel_left₀ n] using mul_mem (f.constant_inv g) v

lemma Test.stable (s : x∈field l (triple a q r)) (t : x∈ringAt l)
    (h : x/variableAt u z∈place u z) :
    P x/variableAt u z∈place u z := by
  by_cases n : x=0
  · rw [n,map_zero,zero_div];exact zero_mem _
  have v := f.table (div_mem s f.next) (fall_table f.prime (oust f.prime n h) t)
  rw [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,f.same,smul_zero,smul_zero,
    zero_add,smul_eq_mul,mul_comm,←div_eq_mul_inv] at v
  exact v

lemma Test.derive (p : Polynomial (constants l)) (h : aeval (variableAt u r) p/variableAt u z ∈ place u z) :
    aeval (variableAt u r) (derivative p)/variableAt u z ∈ place u z := by
  have e : aeval (variableAt u r) p∈field l (triple a q r) := by
    clear h
    induction p using Polynomial.induction_on' with
    | add _ _ a b => rw [map_add];exact add_mem a b
    | monomial n x =>
      rw [aeval_monomial]
      exact mul_mem ((field l (triple a q r)).algebraMap_mem x)
        (pow_mem (SigmaJac3.initial l a q r).2.2 _)
  have s := f.stable e (table_eval l r p) h
  rw [Derivation.map_aeval,smul_eq_mul,mul_comm,mul_div_assoc] at s
  simpa only [inv_mul_cancel_left₀ f.unit.1] using mul_mem f.unit.2 s

#print axioms Test.table
#print axioms Test.stable
#print axioms Test.derive
end
end SigmaResidue3
