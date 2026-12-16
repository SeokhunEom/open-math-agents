import SigmaRecoverPositive

/-! The polynomial obstruction survives reduction at an arbitrary principal ideal. -/

namespace SigmaRecover
noncomputable section
open scoped Classical
variable {K : Type} [CommRing K] {h w r u v : K}

lemma reduction {z : K} (a : z ∣ eqn h r) (b : z ∣ slope h w r) (p : IsUnit (phi r)) :
    z ∣ check h w := by
  let I := Ideal.span ({z} : Set K)
  let f := Ideal.Quotient.mk I
  have e {x : K} : z ∣ x ↔ f x=0 :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  rw [e] at a b ⊢
  have q : eqn (f h) (f r)=0 := by
    simpa only [eqn,phi,map_add,map_pow,map_one,map_mul] using a
  have t : slope (f h) (f w) (f r)=0 := by
    simpa only [slope,phi,map_add,map_pow,map_ofNat,map_one,map_mul] using b
  have j : IsUnit (phi (f r)) := by
    simpa only [phi,map_add,map_pow,map_one] using p.map f
  simpa only [check,obstruction,lhs,rhs,map_add,map_pow,map_one,map_sub,map_ofNat,map_mul]
    using check_zero q t j

#print axioms reduction
end
end SigmaRecover
