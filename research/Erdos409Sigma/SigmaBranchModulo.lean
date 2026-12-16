import SigmaBranchNonzero

/-! The discriminant vanishes modulo the third base under the two transition congruences. -/

namespace SigmaBranch
noncomputable section
open Polynomial
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K]

lemma forced_dvd {R : Type} [CommRing R] {a q b r v u w z : R}
    (s : b*r^2+1=(a+1)*Φ q) (t : z ∣ (b+1)*Φ r-1)
    (x : b=v*(a+1)+u*q+w) (y : z ∣ u*Φ q-v*(a+1)*(2*q+1)) :
    z ∣ test r v u w := by
  let J := Ideal.span ({z} : Set R)
  let f := Ideal.Quotient.mk J
  have vanish {x : R} : z ∣ x ↔ f x=0 :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  rw [vanish] at t y ⊢
  have A : f b*f r^2+1=(f a+1)*Φ (f q) := by
    simpa only [Φ,map_mul,map_add,map_one,map_pow] using congrArg f s
  have B : (f b+1)*Φ (f r)=1 := by
    simpa only [Φ,map_mul,map_add,map_sub,map_one,map_pow,sub_eq_zero] using t
  have E : f b=f v*(f a+1)+f u*f q+f w := by
    simpa only [map_mul,map_add,map_one] using congrArg f x
  have D : f u*Φ (f q)=f v*(f a+1)*(2*f q+1) := by
    simpa only [Φ,map_mul,map_add,map_sub,map_one,map_pow,map_ofNat,sub_eq_zero] using y
  simpa only [test,disc,Φ,map_add,map_pow,map_one,map_mul,map_sub,map_neg,map_ofNat]
    using forced A B E D

omit [CharZero K] in
lemma evaluation (v : K) (u w : K[X]) (r : L) :
    aeval r (test X (C v) u w)=
      test r (algebraMap K L v) (aeval r u) (aeval r w) := by
  simp only [test,disc,Φ,map_add,map_pow,map_one,map_mul,map_sub,map_neg,map_ofNat,
    aeval_C,aeval_X]

#print axioms forced_dvd
#print axioms evaluation
end
end SigmaBranch
