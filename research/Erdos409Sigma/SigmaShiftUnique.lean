import SigmaShiftConstant

/-! For a generic transition there is at most one nonzero shift of the output square coordinate compatible with independent affine changes in all four entries. -/

namespace SigmaShift
noncomputable section
open Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {q a r b : L}
local notation "ι" => algebraMap K L

lemma recover {m : Move K} {w : K} {E : IntermediateField K L} (hr : r ∈ E)
    (hs : m.s≠0) (tr : Transcendental K r) (z : phi q≠0)
    (u : base q a r b) (v : m.Matches q a r b) (p : m.quad q=ι m.c*phi q)
    (e : (1+ι m.h*phi q)*m.quad q=phi q*ι w) : b ∈ E := by
  let D := (r+ι m.s)^2-r^2*ι m.c
  have dn : D≠0 := by
    intro g
    have f : (X+C m.s)^2-X^2*C m.c=(0:K[X]) := by
      apply transcendental_iff_injective.mp tr
      simpa only [map_sub,map_mul,map_add,map_pow,map_zero,aeval_C,aeval_X] using g
    have i := congrArg (Polynomial.eval (0:K)) f
    simp [hs] at i
  have h := identity m u v
  rw [e,p] at h
  have l : b*D=ι w-(ι m.g+ι m.k*(r+ι m.s)^2) := by
    apply mul_left_cancel₀ z
    unfold D
    linear_combination h
  rw [←mul_div_cancel_right₀ b dn,l]
  have t := pow_mem (add_mem hr (E.algebraMap_mem m.s)) 2
  exact E.div_mem (sub_mem (E.algebraMap_mem _) (add_mem (E.algebraMap_mem _) (mul_mem (E.algebraMap_mem _) t)))
    (sub_mem t (mul_mem (pow_mem hr _) (E.algebraMap_mem _)))

theorem unique [CharZero L] {m n : Move K}
    {F E : IntermediateField K L} (x : q ∈ F) (y : r ∈ E)
    (ta : Transcendental F a) (hb : b ∉ E)
    (tq : Transcendental K q) (tr : Transcendental K r) (z : phi q ≠ 0)
    (u : base q a r b) (v : m.Matches q a r b) (w : n.Matches q a r b)
    (hs : m.s≠0) (ht : n.s≠0) : m.s=n.s := by
  by_contra e
  have t := spread m hs tr x ta z u v
  have d := Move.cross u v w x t
  obtain ⟨j,g⟩ := constant ht (Ne.symm e) (show phi (⟨q,x⟩:F) ≠ 0 from
    fun h => z (congrArg (algebraMap F L) h)) d
  have f : (1+ι m.h*phi q)*m.quad q=phi q*ι j := congrArg (algebraMap F L) g
  exact hb (recover y hs tr z u v (multiple m tq f) f)

#print axioms recover
#print axioms unique
end
end SigmaShift
