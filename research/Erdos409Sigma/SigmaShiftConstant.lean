import SigmaShiftJet

/-! The two jets force a proportionality. Over a transcendental coordinate, a quadratic whose quotient by the cyclotomic factor is polynomial must be a scalar multiple of that factor. -/

namespace SigmaShift
noncomputable section
open Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {q a r b : L}
local notation "ι" => algebraMap K L

lemma constant {m n : Move K} (ht : n.s≠0) (ne : n.s≠m.s) [CharZero L]
    (z : phi q ≠ 0) (e : m.bot q*n.top q=n.bot q*m.top q) :
    ∃ C : K,(1+ι m.h*phi q)*m.quad q=phi q*ι C := by
  obtain ⟨a,b⟩ := compare q z e
  let p := m.s^2*(m.s*n.k-n.s*m.k)/(n.s-m.s)
  have g : m.val q=phi q*ι p := by
    have t : ι n.s≠0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr ht
    have s := sub_ne_zero.mpr ((algebraMap K L).injective.ne ne)
    apply mul_left_cancel₀ (mul_ne_zero t s)
    unfold p
    rw [map_div₀,map_sub,map_mul,map_pow,map_sub,map_mul,map_mul]
    calc
      _ = ι n.s*phi q*((ι m.s)^2*(ι m.s*ι n.k-ι n.s*ι m.k)) := by
        linear_combination ι m.s*b-a
      _ = _ := by field_simp
  refine ⟨p+(m.g+m.k*m.s^2),?_⟩
  rw [map_add,map_add,map_mul,map_pow]
  unfold Move.val at g
  linear_combination g

lemma multiple (m : Move K) {w : K} (t : Transcendental K q)
    (e : (1+ι m.h*phi q)*m.quad q=phi q*ι w) :
    m.quad q=ι m.c*phi q := by
  let F : K[X] := X^2+X+1
  let G := C m.c*F+C m.d*X+C m.f
  let R := C w-C m.c-C m.h*G
  have g : C m.d*X+C m.f=F*R := by
    apply transcendental_iff_injective.mp t
    simp only [R,G,F,map_sub,map_add,map_mul,map_pow,map_one,aeval_C,aeval_X]
    unfold Move.quad phi at e
    linear_combination e
  have f : F.natDegree=2 := by
    unfold F
    compute_degree!
  have s : R=0 := by
    by_contra z
    have v := congrArg natDegree g
    rw [natDegree_mul (by intro e;rw [e,natDegree_zero] at f;omega : F≠0) z,f] at v
    have b : (C m.d*X+C m.f).natDegree≤1 := by compute_degree
    omega
  rw [s,mul_zero] at g
  have a := congrArg (aeval q) g
  simp only [map_add,map_mul,map_zero,aeval_C,aeval_X] at a
  unfold Move.quad
  rw [add_assoc,a,add_zero]

#print axioms constant
#print axioms multiple
end
end SigmaShift
