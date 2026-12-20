import SigmaCleanUnique
import SigmaControlledEncodingTypes
import SigmaControlledRecurrence

/-! A product bound strictly below eight thirds gives a two-transition window. -/

namespace SigmaThick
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
open SigmaPlace (region Window)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}

def scope (d e N a q : ℕ) := (a*q)^e ≤ N^(2*e+d)

lemma scope.primes {N a q : ℕ} (s : scope d e N a q) (k : 3*d<2*e)
    (ha : N<a) (hq : N<q) (p : 0<N) :
    a^3≤N^5 ∧ q^3≤N^5 := by
  have b : (a*q)^3 ≤ N^8 := by
    apply (Nat.pow_le_pow_iff_left (by omega : e≠0)).mp
    rw [←pow_mul,mul_comm 3 e,←pow_mul,pow_mul (a*q)]
    exact (Nat.pow_le_pow_left s 3).trans (by
      rw [←pow_mul];exact Nat.pow_le_pow_right p (by omega))
  rw [mul_pow] at b
  have j := Nat.pow_le_pow_left hq.le 3
  have t := Nat.pow_le_pow_left ha.le 3
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos p 3)
    rw [←pow_add]
    exact (Nat.mul_le_mul_left _ j).trans b
  apply Nat.le_of_mul_le_mul_left _ (pow_pos p 3)
  rw [←pow_add]
  exact (Nat.mul_le_mul_right _ t).trans b

def SmallChain (d e N : ℕ) (a q : ℕ → ℕ) :=
  Chain N 4 a q ∧ ∀ j≤3,scope d e N (a j) (q j)

lemma SmallChain.region {N : ℕ} (k : 3*d<2*e) (p : 0<N)
    (c : SmallChain d e N a q) : SigmaPlace.region N a q := by
  have t (j : ℕ) (h : j≤3) : a j^3≤N^5 ∧ q j^3≤N^5 := by
    obtain ⟨_,_,_,_,_,y,z,_⟩ := c.1.1 j (by omega)
    exact (c.2 j h).primes k y z p
  have v := t 0 (by decide)
  refine ⟨⟨fun j h => c.1.1 j (by omega),fun j h => c.1.2 j (by omega)⟩,v.1,v.2,?_⟩
  rw [mul_pow]
  exact (Nat.mul_le_mul v.1 (t 1 (by decide)).1).trans (by rw [←pow_add])

#print axioms scope.primes
#print axioms SmallChain.region
end
end SigmaThick
