import SigmaPlaneDetEvaluation

/-! Compare archimedean column costs with the prime divisibility after lifting. -/

namespace SigmaPlaneDet
noncomputable section
open Filter Finset Matrix MvPolynomial
open scoped Classical
open SigmaLinear (Param)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m n k p t d : ℕ}

lemma implicit (w : Weight ι t) (v : ι → Fin 2 → ℤ)
    (z : Fin 2 → ℤ) (h : ∀ i j,(p:ℤ) ∣ v i j-z j)
    (P : ι → Param 2) (M : Matrix ι ι ℤ)
    (e : ∀ i j,eval (v i) (P j) ≡ M i j [ZMOD (p:ℤ)^t]) :
    (p:ℤ)^t∣M.det := by
  let A : Matrix ι ι ℤ := Matrix.of fun i j => eval (v i) (P j)
  have g : (p:ℤ)^t∣A.det := by
    rw [←det_transpose]
    have k : A.transpose = Matrix.of fun i j =>
        eval (v j-z) (SigmaLinear.shift (P i) z) := by
      ext i j
      simp [A,SigmaLinear.shift_eval]
    rw [k]
    exact polynomials w (fun j => v j-z) h _
  rw [←Nat.cast_pow] at g ⊢
  apply SigmaArc.transfer (B:=A) _ g
  intro i j
  rw [Nat.cast_pow]
  exact Int.modEq_iff_dvd.mp (e i j)

lemma vanish {B : ℕ} (M : Matrix ι ι ℤ) (w : ι → ℕ)
    (h : ∀ i j, |M i j|≤(B:ℤ)^w j) (hb : 1< B)
    (c : (Fintype.card ι).factorial< B) (s : B^k≤ p)
    (v : (∑ j,w j)<k*t)
    (e : (p:ℤ)^t∣M.det) : M.det=0 := by
  by_contra n
  have b : 1<(B:ℤ) := by omega
  have q : |M.det|<(p:ℤ)^t := by
    calc
      _ ≤ _ := SigmaArc.arch M w h
      _ < (B:ℤ)*(B:ℤ)^(∑ j,w j) :=
        mul_lt_mul_of_pos_right (by exact_mod_cast c) (by positivity)
      _ = (B:ℤ)^((∑ j,w j)+1) := (pow_succ' _ _).symm
      _ ≤ (B:ℤ)^(k*t) := pow_le_pow_right₀ b.le v
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast s) _
  have d := Int.le_of_dvd (abs_pos.mpr n) ((dvd_abs _ _).mpr e)
  exact q.not_ge d

#print axioms implicit
#print axioms vanish
end
end SigmaPlaneDet
