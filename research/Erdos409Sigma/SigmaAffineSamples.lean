import SigmaAffineExclude

/-! Prime samples are large, satisfy the required residue conditions and avoid every quadratic cyclotomic value. -/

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

structure Sample (R q a : ℤ) : Prop where
  big : 8 ≤ R
  base : R^2048 ≤ q
  coef : R^2048 ≤ a
  top : a ≤ q^3
  odd : Odd q
  three : ¬3 ∣ q
  residue : a%4=1
  cp : ∀ t : ℤ,0 ≤ t → IsCoprime q (tri t)

lemma Sample.base3 (p : Sample R q a) : 3 ≤ q :=
  le_trans (le_trans (show (3:ℤ) ≤ R by have := p.big;omega)
    (le_self_pow₀ (by have := p.big;omega) (by decide : (2048:ℕ) ≠ 0))) p.base

lemma Sample.coef3 (p : Sample R q a) : 3 ≤ a :=
  le_trans (le_trans (show (3:ℤ) ≤ R by have := p.big;omega)
    (le_self_pow₀ (by have := p.big;omega) (by decide : (2048:ℕ) ≠ 0))) p.coef

lemma prime_sample {u v : ℕ} (t : 8 ≤ R) (p : R^2048 ≤ (u:ℤ)) (b : R^2048 ≤ (v:ℤ))
    (g : (v:ℤ) ≤ (u:ℤ)^3) (pr : u.Prime) (a : u%3=2) (j : v%12=1) :
    Sample R u v := by
  have l := le_trans (le_self_pow₀ (by omega : 1 ≤ R) (by decide : (2048:ℕ) ≠ 0)) p
  refine ⟨t,p,b,g,?_,by omega,by omega,?_⟩
  · exact_mod_cast pr.odd_of_ne_two (by omega)
  intro z e
  obtain ⟨w,rfl⟩ := Int.eq_ofNat_of_zero_le e
  have y := (SigmaShape.disjoint pr a w).isCoprime
  simpa only [SigmaShape.tri,Nat.cast_add,Nat.cast_pow,Nat.cast_one,tri] using y

lemma Sample.coprime (p : Sample R q a) (m : Sample R r b) (n : Sample R s c) :
    IsCoprime ((r*s)^2) (tri q*tri r) := by
  have x := p.base3
  have y := m.base3
  have z := (m.cp q (by omega)).mul_right (m.cp r (by omega))
  have w := (n.cp q (by omega)).mul_right (n.cp r (by omega))
  rw [sq]
  exact (z.mul_left w).mul_left (z.mul_left w)

#print axioms Sample.base3
#print axioms Sample.coef3
#print axioms prime_sample
#print axioms Sample.coprime
end
end SigmaAffineLift
