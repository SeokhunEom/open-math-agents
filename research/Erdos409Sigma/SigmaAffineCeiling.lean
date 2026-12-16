import SigmaAffinePrime

/-! A long path with few slopes must remain in a thin band next to the quintic ceiling, up to the last two samples. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}
variable {f g : Fin 4 → ℤ}
variable {e h : Change}
open Change
set_option exponentiation.threshold 5000
variable {t w : ℚ}
variable {A B : ℚ[X]} {l' : ℚ}
variable {D : ℚ[X]} {m n : ℚ}
variable {K i j : ℕ} {U V' : ℕ → ℤ} {L : ℕ → Change} {F : ℕ → ℚ[X]} {G : ℕ → ℚ}
variable {N : ℕ} {A₀ Q₀ : ℕ → ℕ}

theorem Quintic.ceiling (h : Quintic N K A₀ Q₀) (p : 8 ≤ R) (z : R^2048 ≤ (N:ℤ))
    (l : ∀ j < K,Link (L j) R (Q₀ j) (Q₀ (j+1))) (S : Finset ℚ)
    (c : ∀ j,0 < j → j+4 < K → (L j).slope ∈ S)
    (v : 2*S.card^2+6 < K) (a : i+2 ≤ K) :
    (N:ℤ)^5 < R^600*(A₀ i*(Q₀ i:ℤ)^2) ∧ (Q₀ i:ℤ) < R^120*(N:ℤ) := by
  obtain ⟨_,_,_,_,_,_,q,b⟩ := h.1 i (by omega)
  have t : (Q₀ i:ℤ)^3 < R^600*A₀ i :=
    lt_of_not_ge fun e => v.not_ge (h.length p z l a e S c)
  have y : (N:ℤ) < Q₀ i := by exact_mod_cast q
  have w : 0 < (Q₀ i:ℤ) := by omega
  have k : (Q₀ i:ℤ)^5 < R^600*(A₀ i*(Q₀ i:ℤ)^2) := by
    rw [show (5:ℕ)=3+2 by decide,pow_add,←mul_assoc]
    exact mul_lt_mul_of_pos_right t (by positivity)
  refine ⟨(pow_lt_pow_left₀ y (by omega) (by decide)).trans k,?_⟩
  by_contra! e
  have d := pow_le_pow_left₀ (show 0 ≤ R^120*(N:ℤ) by positivity) e 5
  rw [mul_pow,←pow_mul] at d
  have j : (A₀ i:ℤ)*Q₀ i^2 ≤ (N:ℤ)^5 := by exact_mod_cast b
  exact k.not_ge ((mul_le_mul_of_nonneg_left j (show 0 ≤ R^600 by positivity)).trans d)

#print axioms Quintic.ceiling
end
end SigmaAffineLift
