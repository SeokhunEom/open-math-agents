import SigmaPackBoxWidth

/-! A small base is incompatible with the size of the transported product. -/

namespace SigmaClean
noncomputable section
open SigmaPackBox
variable {K B q r D a n : ℕ} {x y t X Y : ℚ}

lemma lower (p : 0 < a) (v : t ≠ 0)
    (e : x*y^2+1=((a:ℚ)/t^2+1)*((t*q)^2+t*q+1)) :
    (a:ℚ)*q^2 ≤ 2*(|x| * |y|^2+1) := by
  have z : 0 ≤ (a:ℚ)/t^2 := by positivity
  have j : (t*q)^2 ≤ 2*((t*q)^2+t*q+1) := by nlinarith only [sq_nonneg (t*q+1)]
  calc
    (a:ℚ)*q^2 = ((a:ℚ)/t^2)*(t*q)^2 := by field_simp
    _ ≤ ((a:ℚ)/t^2+1)*(2*((t*q)^2+t*q+1)) :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) j (sq_nonneg _) (by positivity)
    _ = 2*(x*y^2+1) := by rw [e];ring
    _ ≤ _ := by rw [sq_abs];gcongr;exact le_abs_self _

lemma incompatible (p : 0 < B) (b : B*n^2 ≤ 4*(a*q^2)) (v : 8*(D*K^7) < n)
    (w : 8 ≤ n) (h : |x| ≤ ((K^2*B:ℕ):ℚ)) (g : |y| ≤ ((D*K^6:ℕ):ℚ))
    (e : (a:ℚ)*q^2 ≤ 2*(|x| * |y|^2+1)) : False := by
  have i : |x| * |y|^2 ≤ ((K^2*B:ℕ):ℚ)*((D*K^6:ℕ):ℚ)^2 := by gcongr
  have l : (B:ℚ)*n^2 ≤ 4*((a:ℚ)*q^2) := by exact_mod_cast b
  have t : B*n^2 ≤ 8*((K^2*B)*(D*K^6)^2+1) := by
    have u : (B:ℚ)*n^2 ≤ 8*(((K^2*B:ℕ):ℚ)*((D*K^6:ℕ):ℚ)^2+1) := by linarith only [i,l,e]
    exact_mod_cast u
  have y := Nat.mul_le_mul_left B (Nat.pow_le_pow_left v.le 2)
  have z := Nat.mul_le_mul (show 1 ≤ B from p) (Nat.pow_le_pow_left w 2)
  nlinarith only [t,y,z]

#print axioms lower
#print axioms incompatible
end
end SigmaClean
