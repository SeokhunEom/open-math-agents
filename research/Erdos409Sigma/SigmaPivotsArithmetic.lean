import SigmaPivotsTriple

/-! In three prime transitions the reduced denominator includes the full square of each output base. -/

namespace SigmaPivots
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
open SigmaShape (disjoint)
open SigmaRank (nextVal)
open SigmaSieve (Chain)
variable {N K : ℕ} {q a : ℕ → ℕ}

def top (q : ℕ → ℕ) := SigmaShape.tri (q 0)*SigmaShape.tri (q 1)*SigmaShape.tri (q 2)
def bottom (q : ℕ → ℕ) := q 1^2*q 2^2*q 3^2

lemma coprime (h : Chain N 3 a q) : (bottom q).Coprime (top q) := by
  have l (i : ℕ) (t : i ≤ 3) : (q i^2).Coprime (top q) := by
    obtain ⟨_,p,_,_,e,_⟩ := h.1 i t
    exact ((((disjoint p e _).mul_right (disjoint p e _)).mul_right
      (disjoint p e _)).pow_left 2)
  exact ((l 1 (by decide)).mul_left (l 2 (by decide))).mul_left (l 3 (by decide))

lemma high (h : Chain N 3 a q) : N*a 0*q 0 ≤ bottom q := by
  have l (i : ℕ) (t : i ≤ 3) : N ≤ q i := (h.1 i t).2.2.2.2.2.2.1.le
  have m := (h.1 0 (by decide)).2.2.2.2.2.2.2
  calc
    N*a 0*q 0 ≤ N*(a 0*q 0^2) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
    _ ≤ N*N^5 := Nat.mul_le_mul_left _ m
    _ = N^2*N^2*N^2 := by ring
    _ ≤ bottom q := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (l 1 (by decide)) _)
      (Nat.pow_le_pow_left (l 2 (by decide)) _)) (Nat.pow_le_pow_left (l 3 (by decide)) _)

lemma side (h : Chain N 3 a q) : q 0 ≤ N^5 ∧ a 0 ≤ N^5 := by
  obtain ⟨p,g,_,_,_,_,_,e⟩ := h.1 0 (by decide)
  exact ⟨le_trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)
    ((Nat.le_mul_of_pos_left _ p.pos).trans e),(Nat.le_mul_of_pos_right _ (pow_pos g.pos 2)).trans e⟩

lemma step (h : Chain N 3 a q) {i : ℕ} (e : i < 3) :
    a (i+1)*q (i+1)^2=nextVal (q i) (a i) := by
  apply Nat.add_right_cancel (m:=1)
  rw [h.2 i e,nextVal];ring

#print axioms coprime
#print axioms high
#print axioms side
#print axioms step
end
end SigmaPivots
