import SigmaQuarticMarkReduction

/-! The normalized second polynomial cannot become identically zero at a large prime. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial
open scoped Classical
variable {u v A T d : ℤ} {F G H B D : ℤ[X]}
local notation "Z₂" => ZMod 2
open Finset
variable {Y N q : ℕ} {K : Type} [Field K]

lemma nonzero_twice {P Q : K[X]} {a b : K} (u : a≠0) (d : b≠0)
    (h : 0<(P^2*Q).natDegree) :
    (C b^2 * Q+C a)*(P^2+C b*P+C b^2)-C a*C b^2 ≠ 0 := by
  intro v
  have e := sub_eq_zero.mp v
  have l : (C b^2 * Q+C a)*(P^2+C b*P+C b^2) ≠ 0 := by
    rw [e]
    exact mul_ne_zero (C_ne_zero.mpr u) (pow_ne_zero _ (C_ne_zero.mpr d))
  have r := mul_ne_zero_iff.mp l
  have k := congrArg natDegree e
  rw [natDegree_mul r.1 r.2,←map_pow,←map_mul,natDegree_C,natDegree_add_C,
    natDegree_C_mul (pow_ne_zero 2 d),natDegree_add_C] at k
  apply h.not_ge
  have p : P.natDegree=0 := by
    by_contra w
    rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_pow] at k
    · omega
    rw [natDegree_pow,natDegree_C_mul d]
    omega
  exact natDegree_mul_le.trans (by rw [natDegree_pow,p];omega)

lemma good_twice (l : Line A T u v) (e : row A T u v=D^2*B) (p : 0< D.natDegree)
    (a : u.natAbs ≤ N) (b : v.natAbs ≤ N) (c : d.natAbs ≤ N) (w : d≠0) :
    good N (twice u d B D) := by
  intro q j h
  let _ : Fact q.Prime := ⟨j⟩
  let f := Int.castRingHom (ZMod q)
  have t : v≠0 := by have z := (decomposition l e p).2.1;rintro rfl;simp at z
  have g := row_large (Int.natAbs_pos.mpr t) (b.trans_lt h) j A T u
  rw [e,Polynomial.map_mul,Polynomial.map_pow] at g
  change (twice u d B D).map f≠0
  simp only [twice,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,
    Polynomial.map_pow,map_C]
  exact nonzero_twice (cast_large (Int.natAbs_pos.mpr l.den.ne') (a.trans_lt h))
    (cast_large (Int.natAbs_pos.mpr w) (c.trans_lt h)) (g.symm ▸ (by decide : 0<(5:ℕ)))

#print axioms nonzero_twice
#print axioms good_twice
end
end SigmaQuarticMark
