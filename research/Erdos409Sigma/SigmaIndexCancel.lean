import SigmaIndexGcd

/-! Clear the old index before imposing a new reduced denominator. -/

namespace SigmaIndex
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaMinor
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}
variable {S T : (I → ℚ) → Prop} {u v : I → ℤ} {d g : ℕ} {r t : ℚ}


lemma factor {m n a b : ℤ} (e : a.natAbs.Coprime b.natAbs)
    (u : g∣n.natAbs) (pos : 0< g)
    (v : (n:ℚ)*b=a*g*m) : g*a.natAbs ∣ n.natAbs := by
  have h : n*b=a*(g:ℤ)*m := by exact_mod_cast v
  have w := congrArg Int.natAbs h
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at w
  obtain ⟨r,z⟩ := u
  rw [z,mul_assoc,mul_comm a.natAbs,mul_assoc] at w
  rw [z]
  exact Nat.mul_dvd_mul_left _ (e.dvd_of_dvd_mul_right
    ⟨m.natAbs,Nat.eq_of_mul_eq_mul_left pos w⟩)

lemma cancel {n a b : ℤ} (e : a.natAbs.Coprime b.natAbs)
    (u : g∣n.natAbs) (pos : 0< g) (h : a*r=(b:ℚ))
    (v : ∃ m : ℤ,(n:ℚ)*r=g*m) : g*a.natAbs ∣ n.natAbs := by
  obtain ⟨m,t⟩ := v
  apply factor (m:=m) e u pos
  rw [←h,mul_left_comm,t,mul_assoc]

#print axioms factor
#print axioms cancel
end
end SigmaIndex
