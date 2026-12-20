import SigmaKeelFactors

/-! At a triple start a stationary leading coefficient forces degree at least five. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

lemma three (e : SigmaTrio.Distinct M B₀ n) (v : eval t (input A Q R)=(n:ℤ))
    (b : Actual t A Q R) : R≠1 := by
  intro y
  rw [input,y,mul_one,eval_mul,eval_pow] at v
  have w := congrArg Int.natAbs v.symm
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow] at w
  have g {r : ℕ} := pair_support (r:=r) (Int.prime_iff_natAbs_prime.mp b.ap)
    (Int.prime_iff_natAbs_prime.mp b.qp) w
  obtain ⟨a,q,r,h,j,k,i,u,z,_,_,_,_,_,_,_,_,_,d⟩ := e
  have f : a∣n := by rw [d]; exact dvd_mul_right ..
  have p : (q*r)∣n := by
    rw [d];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _
  have a₁ := g h f
  have a₂ := g j ((dvd_mul_right ..).trans p)
  have a₃ := g k ((dvd_mul_left ..).trans p)
  omega

lemma five (v : R≠1) (d : 0< A.natDegree ∧ 0< Q.natDegree ∧ (R=1 ∨ 0< R.natDegree)) :
    5≤(input A Q R).natDegree := by
  have r := d.2.2.resolve_left v
  have q := ne_zero_of_natDegree_gt d.2.1
  have w := ne_zero_of_natDegree_gt r
  rw [input,natDegree_mul (ne_zero_of_natDegree_gt d.1) (pow_ne_zero _ (mul_ne_zero q w)),
    natDegree_pow,natDegree_mul q w]
  omega

#print axioms three
#print axioms five
end
end SigmaKeel
