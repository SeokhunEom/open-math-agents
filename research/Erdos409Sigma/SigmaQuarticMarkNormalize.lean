import SigmaQuarticMarkTicket

/-! Pull a second large square back to the normalized degree five polynomial. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial
open scoped Classical
variable {u v A T d : ℤ} {F G H B D : ℤ[X]}
local notation "Z₂" => ZMod 2
open Finset
variable {Y N q : ℕ} {K : Type} [Field K]
open SigmaPolyGraph (Mark Separate)
variable {i b r s z k : ℕ} {S : Finset ℕ}

lemma second_value (j : D.eval (i:ℤ)=d*r) (k : u*(b:ℤ)=d^2*B.eval (i:ℤ))
    (e : z+1=(b+1)*(r^2+r+1)) :
    (twice u d B D).eval (i:ℤ)=u*d^2*z := by
  have t : (z:ℤ)+1=(b+1 : ℤ)*(r^2+r+1) := by exact_mod_cast e
  simp only [twice,eval_sub,eval_mul,eval_pow,eval_add,eval_C,j,←k]
  linear_combination -u*d^2*t

lemma second_hit (l : Level Y) (j : D.eval (i:ℤ)=d*r) (k : u*(b:ℤ)=d^2*B.eval (i:ℤ))
    (p : 0< i) (q : i≤ Y^30) (w : 0< u) (a : u.natAbs≤ Y^12) (m : d≠0) (c : d.natAbs≤ Y^6)
    (t : 0< z) (h : z≤(Y^24)^12) (x : s.Prime) (y : Y^24< s) (f : s^2∣z)
    (e : z+1=(b+1)*(r^2+r+1)) : Hit Y (twice u d B D) i := by
  have v := second_value j k e
  unfold Hit Mark
  rw [v,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  have g : u.natAbs*d.natAbs^2≤ Y^24 := by
    exact (Nat.mul_le_mul a (Nat.pow_le_pow_left c 2)).trans
      (by rw [←pow_mul,←pow_add])
  refine ⟨p,q,(Nat.mul_le_mul g h).trans ?_,?_,s,x,y,dvd_mul_of_dvd_right f _⟩
  · rw [←pow_succ']
    exact Nat.pow_le_pow_right (pow_pos l.pos _) (by decide)
  exact mul_ne_zero (mul_ne_zero w.ne' (pow_ne_zero _ m)) (Nat.cast_ne_zero.mpr t.ne')

lemma positive_deg (m : good N D) (p : r.Prime) (n : N< r)
    (j : D.eval (i:ℤ)=d*r) : 0< D.natDegree := by
  by_contra! h
  have w := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  rw [w,eval_C] at j
  apply m r p n
  rw [w,map_C,j,map_mul]
  have x : Int.castRingHom (ZMod r) (r:ℤ)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvd_rfl
  rw [x,mul_zero,map_zero]

#print axioms second_value
#print axioms second_hit
#print axioms positive_deg
end
end SigmaQuarticMark
