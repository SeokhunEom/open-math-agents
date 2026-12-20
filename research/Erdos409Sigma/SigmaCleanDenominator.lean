import SigmaCleanElementary

/-! Track the six possible small denominator factors after eliminating the cyclotomic polynomial. -/

namespace SigmaClean
noncomputable section
open SigmaPackBox
variable {K B q r D a n : ℕ} {x y t X Y : ℚ}

def expr (a r D : ℕ) (t x y X Y : ℚ) :=
  ((a:ℚ)+t^2)*(y*X+2*x*Y)-(D:ℚ)*r*x*y

lemma expr_bound (a r D : ℕ) (u : t.den ≤ K) (v : x.den ≤ K) (w : y.den ≤ K)
    (i : X.den=1) (j : Y.den=1) : (expr a r D t x y X Y).den ≤ K^6 := by
  have b := sum (a:ℚ) (t^2)
  rw [Rat.den_natCast,Rat.den_pow,one_mul] at b
  have c := product y X
  rw [i,mul_one] at c
  have h := product (2*x) Y
  rw [j,mul_one] at h
  have h₀ : (2*x).den ≤ x.den := Nat.le_of_dvd (Rat.den_pos _) (by
    simpa using SigmaJoint.multiple 2 x)
  have l := (sum (y*X) (2*x*Y)).trans (Nat.mul_le_mul (c.trans w) (h.trans (h₀.trans v)))
  have m := product (D:ℚ) (r:ℚ)
  rw [Rat.den_natCast,Rat.den_natCast,mul_one] at m
  have z := (product ((D:ℚ)*r) x).trans (Nat.mul_le_mul m v)
  rw [one_mul] at z
  unfold expr
  apply (difference _ _).trans
  have f := (product _ _).trans (Nat.mul_le_mul (b.trans (Nat.pow_le_pow_left u 2)) l)
  have e := (product _ _).trans (Nat.mul_le_mul z w)
  exact (Nat.mul_le_mul f e).trans (by ring_nf;exact le_rfl)

#print axioms expr_bound
end
end SigmaClean
