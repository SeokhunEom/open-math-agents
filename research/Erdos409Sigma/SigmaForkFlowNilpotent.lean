import SigmaForkFlowSingle
import SigmaForkFlowShift

/-! A nilpotent flow cannot have two square outputs separated by a simple zero. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}

theorem nilpotent [CharZero F] [CharZero K]
    (R : Subring K) (iR : ∀ n : ℕ,0<n → (n:K)⁻¹∈R)
    (h : D A=0) (j : D B=0) (u : A≠0) (v : B≠0) (na : A⁻¹∈R) (nb : B⁻¹∈R)
    (dr : D r≠0) (db : D b≠0) (dx : D x≠0) (ny : y≠0)
    (e : D (b*r^2)=A*(r*y)) (e' : D (x*y^2)=B*(y*r))
    (l : b∈part D 0) (k : x∈part D 0) (p : r∈part D 0) (s : y∈part D 0)
    (diff : x*y^2-t*(b*r^2)=c) (dt : D t=0) (dc : D c=0) (sc : Single R c)
    (bi : b∈R) (bd : D b∈R) (xd : D x∈R)
    (xi : ∀ i : ℕ,D^[i] x∈R) (yi : ∀ i : ℕ,D^[i] y∈R) : False := by
  obtain ⟨sb,sx,d,dp,hb⟩ := slopes h j u v db dx dr e e' l k p s ny
  have nr : r≠0 := fun i => dr (by rw [i,D.map_zero])
  obtain ⟨m,f,fm⟩ := depth p nr
  obtain ⟨n,g,gn⟩ := depth s ny
  have mr : D^[m+1] r=0 := by
    rw [Function.iterate_succ_apply',(terminal_order fm).1,(terminal_order fm).2]
  have myn : D^[n+1] y=0 := by
    rw [Function.iterate_succ_apply',(terminal_order gn).1,(terminal_order gn).2]
  have z : (2*(d:K)+1)^2∈R := R.pow_mem
    (R.add_mem (R.mul_mem (by simp) (by simp)) R.one_mem) _
  let T := -(b/D b)
  have ti : T∈R := R.neg_mem (by rw [div_eq_mul_inv]; exact R.mul_mem bi (slope_inverse na nb xd hb u v z))
  have tb : value D T b=0 := by rw [eval_linear _ sb];dsimp [T];field_simp;ring
  have l1 := eval_deriv nr e h mr myn sb T
  rw [tb,mul_zero,zero_mul,add_zero] at l1
  have l2 := eval_deriv ny e' j myn mr sx T
  have wx := slope_inverse na nb bd (t:=D x) (by rw [mul_right_comm];exact hb) u v z
  exact blocked iR sc (closed_eval iR xi (show D^[2] x=0 from sx) ti)
    (closed_eval iR yi myn ti) (closed_eval iR
      (fun i => by rw [←Function.iterate_succ_apply];exact yi _) (take_one myn) ti)
    dx db (eval_diff diff dt dc sx myn sb mr T tb) l1 l2 dp hb wx

#print axioms nilpotent
end
end SigmaForkFlow
