import SigmaOrderedAll

/-! Raise the level using only the square factors, with the support bound supplied by the original height. -/

namespace SigmaOrdered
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
open SigmaUltralog (Z N)
open SigmaRank (Run Tag Difference readAt)
open SigmaSaving (starts first initial input output atStep)
variable {I : Type} {D₀ h m M B : ℕ} {q a : ℕ → ℕ}
open MvPolynomial
open SigmaSieve (Chain)
variable {U : ℕ}

lemma raised (mp : 0 < m) (big : 256 ≤ M) (e : Chain M m a q)
    (le : M ≤ U) (lo : ∀ i ≤ m, U < q i) : Run m U q a := by
  refine ⟨mp,?_⟩
  intro i hi
  have p := (SigmaSaving.chain_run mp big e).row i hi
  obtain ⟨_,pq,pa,py,pb,ne,_,_,cap,w⟩ := p
  exact ⟨big.trans le,pq,pa,py,pb,ne,lo i hi.le,lo (i+1) hi,
    cap.trans (Nat.pow_le_pow_left le 5),w⟩

lemma raise_low (mp : 0 < m) (big : 256 ≤ M) (e : Chain M m a q)
    (le : M ≤ U) (lo : ∀ i ≤ m, U < q i)
    (k : M^(5*h)*U ≤ U^((D₀+1)*h)) : Low D₀ h m U q a := by
  refine ⟨raised mp big e le lo,?_⟩
  have c : a 0*q 0*U ≤ M^5 :=
    (Nat.mul_le_mul_left _ (lo 0 (Nat.zero_le m)).le).trans
      (by rw [mul_assoc,←sq];exact (SigmaSaving.chain_run mp big e).init.cap)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < U by omega) h)
  rw [mul_right_comm,←mul_pow,←pow_add]
  rw [pow_mul M,add_mul,one_mul] at k
  exact (Nat.mul_le_mul_right U (Nat.pow_le_pow_left c _)).trans k

#print axioms raised
#print axioms raise_low
end
end SigmaOrdered
