import SigmaRouteLength

/-! A large composite square root splits into two factors, both above the divisor threshold. -/

namespace SigmaHeavy
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}

def Rough (M n : ℕ) : Prop := ∀ q : ℕ,1< q → q∣n → M< q

def Deep (M n : ℕ) : Prop :=
  Rough M n ∧ ∃ a u v : ℕ,a.Prime ∧ a%12=1 ∧ M< a ∧ M< u ∧ M< v ∧ n=a*(u*v)^2

def Simple (n : ℕ) : Prop :=
  ∃ a q : ℕ,a.Prime ∧ q.Prime ∧ a≠q ∧ q%3=2 ∧ n=a*q^2

lemma split_root (h : Rough M n) (r : u∣n) (g : 1< u) (p : ¬u.Prime) :
    ∃ w t,M< w ∧ M< t ∧ u=w*t := by
  obtain ⟨w,⟨t,e⟩,a,c⟩ := Nat.exists_dvd_of_not_prime2 g p
  have b : 1< t := by
    by_contra! z
    have := Nat.mul_le_mul_left w z
    omega
  exact ⟨w,t,h w a ((show w∣u from ⟨t,e⟩).trans r),
    h t b ((show t∣u from ⟨w,e.trans (mul_comm _ _)⟩).trans r),e⟩

lemma square_part (h : Rough M n) (p : a.Prime) (r : a%12=1)
    (t : 1< u) (z : n=a*u^2) (c : ¬u.Prime) : Deep M n := by
  have g : M< a := h _ p.one_lt (by rw [z];exact dvd_mul_right ..)
  have f : u∣n := by rw [z];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  obtain ⟨v,w,y,b,e⟩ := split_root h f t c
  exact ⟨h,a,v,w,p,r,g,y,b,by rw [←e,z]⟩

#print axioms split_root
#print axioms square_part
end
end SigmaHeavy
