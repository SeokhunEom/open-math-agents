import SigmaQuarticMarkBound
import SigmaTallAvoid

/-! Fixed fourth-power bases give a linear output polynomial and a short list of marks. -/

namespace SigmaQuarticMark
noncomputable section
open Finset Polynomial Filter
open scoped Classical
open SigmaMoving (Matches Sizes OnCurve Cover)
open SigmaSkew (On Fits)
variable {Y N x q a b i j r k w z : ℕ} {P : ℚ[X]} {S : Finset (ℕ × ℕ)} {m c : ℚ}

structure Case (Y : ℕ) (p : ℕ × ℕ) : Prop where
  base : 0 < p.1
  top : 0 < p.2
  odd : Odd p.1
  other : p.2%4=1
  short : p.1≤ Y^30
  small : p.2≤ Y^30
  marked : ∃ b r : ℕ,r.Prime ∧ Y^24< r ∧ 0< b ∧ b*r^2 ≤ (Y^24)^8 ∧
    b*r^2+1=(p.2+1)*(p.1^4+p.1^3+p.1^2+p.1+1) ∧ Repeat Y r b

def vertical (q : ℕ) : ℤ[X] := (X+1)*C (geo.eval (q:ℤ))-1

lemma Case.vertical_hit (a : Case Y (q,x)) (m : Level Y) : Hit Y (vertical q) x := by
  obtain ⟨b,r,p,k,t,f,e,_⟩ := a.marked
  change b*r^2+1=(x+1)*(q^4+q^3+q^2+q+1) at e
  have v : (vertical q).eval (x:ℤ)=b*(r:ℤ)^2 := by
    simp [vertical,geo]
    have y : (b:ℤ)*r^2+1=(x+1 : ℤ)*(q^4+q^3+q^2+q+1) := by exact_mod_cast e
    linear_combination -y
  unfold Hit SigmaPolyGraph.Mark
  rw [v,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,Int.natAbs_natCast]
  exact ⟨a.top,a.small,f.trans (Nat.pow_le_pow_right (pow_pos m.pos _) (by decide)),
    mul_ne_zero (Nat.cast_ne_zero.mpr t.ne') (pow_ne_zero _ (Nat.cast_ne_zero.mpr p.ne_zero)),
    r,p,k,dvd_mul_left _ _⟩

lemma vertical_good (q N : ℕ) : good N (vertical q) := by
  intro r p _ h
  let _ : Fact r.Prime := ⟨p⟩
  have a := congrArg (eval (-1:ZMod r)) h
  simp [vertical] at a

lemma vertical_simple (q : ℕ) : SigmaPolyGraph.Separate (vertical q) (derivative (vertical q)) := by
  intro H _ v h
  have a : H ∣ 1 := by
    simp only [vertical,map_sub,derivative_mul,map_add,derivative_C,derivative_one,
      derivative_X,add_zero,mul_zero,one_mul,sub_zero] at h
    have w := dvd_sub (dvd_mul_of_dvd_right h (X+1)) v
    simpa only [vertical,sub_sub_cancel] using w
  exact natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one a)

#print axioms Case.vertical_hit
#print axioms vertical_good
#print axioms vertical_simple
end
end SigmaQuarticMark
