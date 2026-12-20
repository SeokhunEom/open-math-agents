import SigmaCrossGrowthTight

/-! The leading derivative in a linear cofactor chart. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable [CharZero K]

omit [CharZero K] in
lemma differential (e : D (b*r^2)=A*(r*y)) (nr : r≠0) :
    D b*r+2*b*D r=A*y := by
  rw [sq,D.leibniz,D.leibniz] at e
  simp only [smul_eq_mul] at e
  apply mul_left_cancel₀ nr
  linear_combination e

lemma raised (e : D (b*r^2)=A*(r*y)) (nr : r≠0) (h : D A=0)
    (l : D (D b)=0) (n : ℕ) :
    (2*(n:K)+1)*D b*D^[n] r+2*b*D (D^[n] r)=A*D^[n] y := by
  induction n with
  | zero => simpa using differential e nr
  | succ n ih =>
    have g := congrArg D ih
    have k : D (2*(n:K)+1)=0 := by
      rw [map_add,D.leibniz,numeral _ 2,D.map_natCast,D.map_one_eq_zero]
      simp
    rw [map_add,D.leibniz _ (D^[n] r),D.leibniz _ (D (D^[n] r)),
        D.leibniz _ (D b),k,l,D.leibniz _ b,numeral _ 2,D.leibniz A,h] at g
    simp only [smul_eq_mul] at g
    rw [Nat.cast_succ,Function.iterate_succ_apply',Function.iterate_succ_apply']
    linear_combination g

lemma at_top (e : D (b*r^2)=A*(r*y)) (h : D A=0)
    (l : D (D b)=0) (p : Depth D 0 r n f) (s : Depth D 0 y n g) :
    (2*(n:K)+1)*D b*f=A*g := by
  have t := raised e p.input_ne h l n
  obtain ⟨v,w⟩ := terminal_order p
  rw [v,w,(terminal_order s).1,mul_zero,add_zero] at t
  exact t

#print axioms differential
#print axioms raised
#print axioms at_top
end
end SigmaForkFlow
