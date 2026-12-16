import SigmaTranslatedPrimeStep

/-! An affine coordinate contributes at most the reciprocal of the period to the normalized change in the next coefficient. -/

namespace SigmaTranslatedPrime
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

lemma linear (h : f.natDegree=1) (z : ℚ) :
    f.eval z=f.eval 0+f.leadingCoeff*z := by
  have r (y : ℚ) : f.eval y=f.coeff 1*y+f.coeff 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h.le]
    simp
  rw [r,r,leadingCoeff,h]
  ring

def contribution (f : ℚ[X]) : ℚ :=
  if f.natDegree=1 then 1/f.leadingCoeff else 0

lemma Large.limit (v : Large p f) (t : 0 < p) :
    (p:ℚ)*contribution f ≤ 1 := by
  unfold contribution
  split
  next h =>
    have y := leadingCoeff_ne_zero.mpr v.nonzero
    rcases lt_or_gt_of_ne y with b|b
    · have a := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) p)
        (div_nonpos_of_nonneg_of_nonpos zero_le_one b.le)
      exact a.trans zero_le_one
    rw [←mul_div_assoc,mul_one,div_le_iff₀ b,one_mul]
    by_contra! u
    obtain ⟨m,_,_,e⟩ := v 0 (Nat.zero_le _)
    obtain ⟨n,_,_,j⟩ := v 1 t
    rw [Nat.cast_zero] at e
    rw [Nat.cast_one,linear h,e,mul_one] at j
    have g : m < n := by exact_mod_cast (show (m:ℚ) < n by linarith)
    have w : ((n-m:ℕ):ℚ)=f.leadingCoeff := by rw [Nat.cast_sub g.le];linarith
    have c : n-m ≤ p := by exact_mod_cast (w.trans_le u.le)
    apply v.obstruction (by omega : 0<n-m) c
    exact Or.inl (fun i => by rw [linear h,w])
  simp

#print axioms linear
#print axioms Large.limit
end
end SigmaTranslatedPrime
