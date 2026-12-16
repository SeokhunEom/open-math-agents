import SigmaOrderedLocal

/-! Each of a subpower number of intervals admits a positive anchor just below its integer points, with a strict power saving for the translated states. -/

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
variable {I : Type} {h m M B : ℕ} {q a : ℕ → ℕ}
open MvPolynomial
def bucket (B T n : ℕ) := B*n/(T+1)

lemma bucket_lt {B T n : ℕ} (p : 0< B) (q : n≤ T) : bucket B T n< B := by
  rw [bucket,Nat.div_lt_iff_lt_mul (Nat.succ_pos T)]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le q) p

def left (b T i : ℕ) := max 1 ((i*(T+1)-1)/b)

lemma gap {b T x i : ℕ} (p : 0 < b) (k : b ≤ T) (l : 1 < x)
    (e : bucket b T x = i) : left b T i < x ∧ b*(x-left b T i) ≤ 2*T := by
  have a : i*(T+1) ≤ b*x := by
    rw [←e,bucket]
    rw [mul_comm]
    exact Nat.mul_div_le ..
  have v := Nat.lt_mul_div_succ (b*x) (Nat.succ_pos T)
  unfold bucket at e
  rw [e,Nat.succ_eq_add_one,mul_add,mul_one,mul_comm _ i] at v
  have u : left b T i < x := by
    unfold left
    refine max_lt l ((Nat.div_lt_iff_lt_mul p).mpr ?_)
    rw [mul_comm x b]
    have t := Nat.mul_pos p (show 0 < x by omega)
    omega
  have f : i*(T+1)-1 < b*(left b T i+1) := by
    exact (Nat.lt_mul_div_succ _ p).trans_le
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_max_right ..)))
  rw [mul_add b,mul_one] at f
  rw [Nat.mul_sub]
  omega

lemma anchors (p : 0 < h) (l : 5^h ≤ M) :
    ∃ b : ℕ,0 < b ∧ b^h ≤ M ∧ ∀ x : ℕ,1 < x → x ≤ M^5 →
      ∃ i : Fin b,let B := left b (M^5) i.val; 0 < B ∧ B < x ∧ (x-B)^(2*h)*M ≤ M^(5*(2*h)) := by
  let b := h.nthRoot M
  have a : 5 ≤ b := (Nat.le_nthRoot_iff p.ne').mpr l
  have t : 0 < b := by omega
  have r : b^h ≤ M := Nat.pow_nthRoot_le (Or.inl p.ne')
  have k : b ≤ M^5 := (Nat.le_self_pow p.ne' b).trans
    (r.trans (Nat.le_self_pow (by decide) _))
  have c : 2^(2*h)*M ≤ b^(2*h) := by
    rw [pow_mul,pow_mul]
    apply (Nat.mul_le_mul_left _ (Nat.lt_pow_nthRoot_add_one p.ne' M).le).trans
    rw [←mul_pow]
    exact Nat.pow_le_pow_left (show 2^2*(b+1) ≤ b^2 by nlinarith) _
  refine ⟨b,t,r,?_⟩
  intro x u g
  let i : Fin b := ⟨bucket b (M^5) x,bucket_lt t g⟩
  obtain ⟨f,d⟩ := gap (i:=i.val) t k u rfl
  refine ⟨i,show 1 ≤ max 1 _ from le_max_left ..,f,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (pow_pos t (2*h))
  rw [←mul_assoc,←mul_pow,pow_mul M 5]
  apply (Nat.mul_le_mul_right M (Nat.pow_le_pow_left d _)).trans
  rw [mul_pow,mul_right_comm]
  exact Nat.mul_le_mul_right _ c

#print axioms gap
#print axioms anchors
end
end SigmaOrdered
