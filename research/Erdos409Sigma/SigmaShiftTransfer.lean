import SigmaShiftPole

/-! If the new square coordinate is translated, the old input cofactor cannot be transcendental over both square coordinates. -/

namespace SigmaShift
noncomputable section
open Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {q a r b : L}
local notation "ι" => algebraMap K L

variable {F : IntermediateField K L}

lemma phi_mem {E : IntermediateField K L} {x : L} (h : x ∈ E) : phi x ∈ E :=
  add_mem (add_mem (pow_mem h _) h) (one_mem _)

lemma forces (m : Move K) (hs : m.s≠0) (tr : Transcendental K r)
    (z : phi q≠0) (u : base q a r b) (v : m.Matches q a r b)
    {E : IntermediateField K L} (x : q ∈ E) (y : r ∈ E) : a ∈ E := by
  have d := identity m u v
  let D := (r+ι m.s)^2*phi q-r^2*m.quad q
  have dn : D ≠ 0 := by
    intro w
    exact pole m hs tr z w (by rw [←d];change b*D=0;rw [w,mul_zero])
  have g : m.quad q ∈ E := add_mem (add_mem (mul_mem (E.algebraMap_mem _) (phi_mem x))
    (mul_mem (E.algebraMap_mem _) x)) (E.algebraMap_mem _)
  have t := pow_mem (add_mem y (E.algebraMap_mem m.s)) 2
  have dd : D ∈ E := sub_mem (mul_mem t (phi_mem x)) (mul_mem (pow_mem y _) g)
  have bb : b ∈ E := by
    rw [←mul_div_cancel_right₀ b dn]
    unfold D
    rw [d]
    exact div_mem (sub_mem
      (mul_mem (add_mem (one_mem _) (mul_mem (E.algebraMap_mem _) (phi_mem x))) g)
      (mul_mem (phi_mem x) (add_mem (E.algebraMap_mem _) (mul_mem (E.algebraMap_mem _) t)))) dd
  have e : (b*r^2+1)/phi q-1=a := by rw [show b*r^2+1=_ from u,mul_div_cancel_right₀ _ z,add_sub_cancel_right]
  rw [←e]
  exact sub_mem (div_mem (add_mem (mul_mem bb (pow_mem y _)) (one_mem _)) (phi_mem x)) (one_mem _)

theorem spread (m : Move K) (hs : m.s≠0) (tr : Transcendental K r) (x : q ∈ F)
    (ta : Transcendental F a) (z : phi q≠0) (u : base q a r b)
    (v : m.Matches q a r b) : Transcendental F r := by
  intro y
  let E := algebraicClosure F L
  have t : q ∈ E := E.algebraMap_mem (⟨q,x⟩ : F)
  have e : r ∈ E := mem_algebraicClosure_iff.mpr y
  exact ta (mem_algebraicClosure_iff.mp
    (show a∈E from forces (E:=E.restrictScalars K) m hs tr z u v t e))

#print axioms phi_mem
#print axioms forces
#print axioms spread
end
end SigmaShift
