import SigmaOffsetShifted

/-! Uniqueness of the bottom two signed digits of a multiple of the square of a large base. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
open SigmaAffineLift.Change
variable {R a b : ℤ} {K i N : ℕ} {U V : ℕ → ℤ} {L : ℕ → Change} {A₀ Q₀ : ℕ → ℕ}
set_option exponentiation.threshold 5000
variable {x₀ c s : ℤ} {j k : ℕ} {f g : Fin 4 → ℤ}
variable {p : Quint}

lemma digits (l : |a| < r) (m : |b| < r)
    (e : a+b*r+c*r^2=x₀*r^2) : a=0 ∧ b=0 ∧ c=x₀ := by
  have hr : r ≠ 0 := (lt_of_le_of_lt (abs_nonneg _) l).ne'
  have i : a=0 := by
    apply Int.eq_zero_of_abs_lt_dvd _ l
    exact ⟨x₀*r-c*r-b,by linear_combination e⟩
  have t : b+c*r=x₀*r := by
    apply mul_right_cancel₀ hr
    linear_combination e-i
  have j : b=0 := by
    apply Int.eq_zero_of_abs_lt_dvd _ m
    exact ⟨x₀-c,by linear_combination t⟩
  exact ⟨i,j,mul_right_cancel₀ hr (by linear_combination t-j)⟩

structure Local (R : ℤ) (k : ℕ) (q a x : ℤ) (f : Fin 4 → ℤ) : Prop where
  den : Size R k x
  ne : x ≠ 0
  coef : ∀ i, Size R k (f i)
  value : (cubic f).eval q=x*a

lemma Local.next (l : Local R k q a x₀ f) (t : k+20 < 2048) (u : Row q a r b)
    (z : R^2048 ≤ r) (s₀ : Size R 1 (q-r)) :
    (poly x₀ f).rem0 (q-r)=0 ∧ (poly x₀ f).rem1 (q-r)=0 ∧
    Local R (k+20) r b x₀ ((poly x₀ f).quotient (q-r)) := by
  have d := data l.den l.coef
  have y := high l.den.big z t
  have e := expand x₀ (q-r) r f
  rw [add_sub_cancel,l.value] at e
  unfold Row at u
  obtain ⟨i,j,k'⟩ := digits ((d.rem0 s₀).bound.trans_lt y) ((d.rem1 s₀).bound.trans_lt y)
    (c:=(cubic ((poly x₀ f).quotient (q-r))).eval r) (x₀:=x₀*b) (by linear_combination -e-x₀*u)
  exact ⟨i,j,l.den.raise (by omega),l.ne,d.coefs s₀,k'⟩

#print axioms digits
#print axioms Local.next
end
end SigmaOffset
