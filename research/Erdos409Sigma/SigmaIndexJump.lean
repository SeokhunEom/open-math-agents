import SigmaIndexInsert

/-! A new denominator divides the ratio of determinant indices. -/

namespace SigmaIndex
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaMinor
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}
variable {S T : (I → ℚ) → Prop} {u v : I → ℤ} {d g : ℕ} {r t : ℚ}


theorem jump {a b : ℤ}
    (v : ∀ z,T z → S z) (r : Rich B S) (h : Bounded B y)
    (e : S y) (m : Integral x T) (c : a.natAbs.Coprime b.natAbs)
    (t : a*form x y=(b:ℚ)) : index B S*a.natAbs∣index B T := by
  apply greatest
  intro H w
  have u : ok B S H := ⟨w.1,fun i => v _ (w.2 i)⟩
  exact cancel c (divides u) (limits r).1 t (clear u h e (fun i => m _ (w.2 i)))

theorem gain {a b : ℤ}
    (v : ∀ z,T z → S z) (r : Rich B S) (h : Bounded B y) (e : S y)
    (m : Integral x T) (c : a.natAbs.Coprime b.natAbs)
    (t : a*form x y=(b:ℚ)) :
    a.natAbs ∣ index B T / index B S := by
  obtain ⟨w,d⟩ := mono B v
  have g := jump v r h e m c t
  rw [d,Nat.mul_div_cancel_left _ (limits r).1]
  rw [d] at g
  exact Nat.dvd_of_mul_dvd_mul_left (limits r).1 g

#print axioms jump
#print axioms gain
end
end SigmaIndex
