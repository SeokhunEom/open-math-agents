import SigmaCapacityUnique
import SigmaTallAvoid

/-! Individual prime bounds below the square of the scale include the strict quartic state range. -/

namespace SigmaFourthCap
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (exps expansion witness)
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window fee level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaControlled (Route)
open SigmaLocalization (chart chart_mem)
open SigmaPackBox (Low Fit)

def scope (d e N a q : ℕ) := a^e ≤ N^(e+d) ∧ q^e ≤ N^(e+d)

lemma from_state {N a q : ℕ} (p : 0 < N) (h : N < a) (k : N < q)
    (w : (a*q^2)^e ≤ N^(3*e+d)) : scope d e N a q := by
  have z : a^e*q^e*N^e ≤ N^(3*e+d) := by
    apply le_trans _ w
    rw [←mul_pow,←mul_pow,mul_assoc,sq]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ k.le)) e
  have v : a^e*q^e ≤ N^(2*e+d) := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos p e)
    rwa [←pow_add,show 2*e+d+e=3*e+d by omega]
  have f (x y : ℕ) (m : N < y) (b : x^e*y^e ≤ N^(2*e+d)) : x^e ≤ N^(e+d) := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos p e)
    rw [←pow_add,show e+d+e=2*e+d by omega]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left m.le e)).trans b
  exact ⟨f a q k v,f q a h (by rw [mul_comm];exact v)⟩

lemma taller {N a : ℕ} (p : 0 < N) (k : d < e) (m : a^e ≤ N^(e+d)) :
    a ≤ SigmaTall.high (e+24) N := by
  rw [SigmaTall.high_spec (by omega)]
  apply (Nat.pow_le_pow_iff_left (by omega : e≠0)).mp
  rw [←pow_mul a,mul_comm (e+24),pow_mul]
  apply (Nat.pow_le_pow_left m (e+24)).trans
  rw [←pow_mul,←pow_mul,show 2*(e+24)-1=2*e+47 by omega]
  apply Nat.pow_le_pow_right p
  nlinarith only [k,Nat.mul_le_mul_right (e+24) k]

def SmallChain (d e N : ℕ) (a q : ℕ → ℕ) :=
  Chain N 4 a q ∧ ∀ j≤3,scope d e N (a j) (q j)

#print axioms from_state
#print axioms taller
end
end SigmaFourthCap
