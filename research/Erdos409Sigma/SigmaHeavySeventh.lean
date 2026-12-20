import SigmaHeavyVisits

/-! Below the seventh power of the divisor threshold the two factors in the square part are prime. -/

namespace SigmaHeavy
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}

lemma left_prime (m : 1≤ M) (h : Rough M n) (b : n≤ M^7)
    (p : M< a) (y : M< u) (t : M< v) (w : n=a*(u*v)^2) : u.Prime := by
  have f : u∣n := by
    rw [w]
    exact dvd_mul_of_dvd_right ((dvd_mul_right u v).trans (dvd_pow_self _ (by decide))) _
  by_contra z
  obtain ⟨s,r,g,e,c⟩ := split_root h f (m.trans_lt y) z
  have i : M^2 < u := by rw [sq,c];exact Nat.mul_lt_mul_of_lt_of_lt g e
  have k : M^3 < u*v := by rw [pow_succ];exact Nat.mul_lt_mul_of_lt_of_lt i t
  have l : M*(M^3)^2 < a*(u*v)^2 :=
    Nat.mul_lt_mul_of_lt_of_lt p (Nat.pow_lt_pow_left k (by decide))
  rw [←pow_mul,←pow_succ',←w] at l
  exact l.not_ge b

def Five (M n : ℕ) :=
  ∃ a q r : ℕ,a.Prime ∧ q.Prime ∧ r.Prime ∧ a%12=1 ∧ M< a ∧ M< q ∧ M< r ∧ n=a*(q*r)^2

lemma Deep.five (h : Deep M n) (m : 1≤ M) (b : n≤ M^7) : Five M n := by
  obtain ⟨z,a,u,v,p,r,c,y,t,e⟩ := h
  exact ⟨a,u,v,p,left_prime m z b c y t e,
    left_prime m z b c t y (by rw [mul_comm v u];exact e),r,c,y,t,e⟩

lemma width (m : 0< M) (p : M< a) (y : M< u) (t : M< v) (w : n=a*(u*v)^2) :
    a*M^4 < n ∧ u*M^4 < n ∧ v*M^4 < n := by
  have h : M^2 < u*v := by rw [sq];exact Nat.mul_lt_mul_of_lt_of_lt y t
  rw [w]
  refine ⟨Nat.mul_lt_mul_of_pos_left (by rw [show M^4=(M^2)^2 by ring];exact Nat.pow_lt_pow_left h (by decide)) (m.trans p),?_,?_⟩
  · calc
      _ < u*((a*v)*(u*v)) := Nat.mul_lt_mul_of_pos_left (by
        rw [show M^4=M^2*M^2 by ring]
        exact Nat.mul_lt_mul_of_lt_of_lt (by rw [sq];exact Nat.mul_lt_mul_of_lt_of_lt p t) h)
          (m.trans y)
      _ = _ := by ring
  calc
    _ < v*((a*u)*(u*v)) := Nat.mul_lt_mul_of_pos_left (by
      rw [show M^4=M^2*M^2 by ring]
      exact Nat.mul_lt_mul_of_lt_of_lt (by rw [sq];exact Nat.mul_lt_mul_of_lt_of_lt p y) h)
        (m.trans t)
    _ = _ := by ring

#print axioms left_prime
#print axioms Deep.five
#print axioms width
end
end SigmaHeavy
