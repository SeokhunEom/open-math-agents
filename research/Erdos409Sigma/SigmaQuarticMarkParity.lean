import SigmaQuarticMarkTop

/-! Any nonconstant square divisor forces both primitive slope coordinates to be odd. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial
open scoped Classical
variable {u v A T d : ℤ} {F G H B D : ℤ[X]}
local notation "Z₂" => ZMod 2

structure Line (A T u v : ℤ) : Prop where
  top : 0< A
  base : 0< T
  other : A%4=1
  odd : Odd T
  den : 0< u
  prim : IsCoprime u v

lemma row_deg (A T u v : ℤ) : (row A T u v).natDegree≤5 := by
  unfold row geo
  compute_degree!

lemma row_ne (l : Line A T u v) : row A T u v ≠ 0 := by
  intro h
  have a := congrArg (eval T) h
  simp [row,geo] at a
  have s := l.top
  have t := l.base
  have p := l.den
  have b : 1 < (A+1)*(T^4+T^3+T^2+T+1) :=
    one_lt_mul_of_lt_of_le (by omega) (by
      have : 0 < T^4+T^3+T^2+T := by positivity
      omega)
  have c := mul_lt_mul_of_pos_left b p
  rw [mul_one,←mul_assoc] at c
  linarith

lemma parity (l : Line A T u v) (h : Irreducible G) (p : 0< G.natDegree)
    (d : G^2 ∣ row A T u v) : Odd u ∧ Odd v := by
  have k := pin_factor h p l.den.ne' d
  have e := natDegree_le_of_dvd d (row_ne l)
  rw [natDegree_pow] at e
  have i := row_deg A T u v
  have f := small_factor l.top l.other l.odd k (by omega)
  have w : Odd A := Int.odd_iff.mpr (by have := l.other;omega)
  have b := map_dvd red k
  rw [pin_red w l.odd] at b
  have j := mono_div b
  rw [f] at j
  have m := map_dvd red ((dvd_pow_self G (by decide : 2≠0)).trans d)
  rw [j] at m
  have o : X ∣ red (row A T u v) := (dvd_pow_self _ p.ne').trans m
  obtain ⟨H,r⟩ := o
  have z := congrArg (eval (0:Z₂)) r
  simp only [row,geo,map_add,map_mul,map_sub,map_pow,map_one,red_C,red_X,
    ZMod.intCast_eq_one_iff_odd.mpr w,ZMod.intCast_eq_one_iff_odd.mpr l.odd,
    eval_sub,eval_mul,eval_C,eval_add,eval_pow,eval_X,eval_one] at z
  have q : (u:Z₂)=(v:Z₂) := by linear_combination z
  suffices su : Odd u by
    exact ⟨su,ZMod.intCast_eq_one_iff_odd.mp (q.symm.trans (ZMod.intCast_eq_one_iff_odd.mpr su))⟩
  by_contra su
  have dv : ¬Odd v := by rw [←ZMod.intCast_eq_one_iff_odd,←q];exact mt ZMod.intCast_eq_one_iff_odd.mp su
  have e := l.prim.isUnit_of_dvd' (show 2 ∣ u from Int.dvd_of_emod_eq_zero (by
    rw [Int.odd_iff] at su
    omega)) (by rw [Int.odd_iff] at dv;omega)
  exact (by rw [Int.isUnit_iff_natAbs_eq];decide : ¬ IsUnit (2:ℤ)) e

#print axioms row_deg
#print axioms row_ne
#print axioms parity
end
end SigmaQuarticMark
