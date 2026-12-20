import SigmaKeelStep

/-! All prime factors in a polynomial step inherit the roughness bound by evaluation. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)

lemma large (s : Rough L n) (v : eval t I=(n:ℤ)) (b : P∣I) (a : 2≤ eval t P) :
    (L:ℤ)< eval t P := by
  have e := Int.natAbs_dvd_natAbs.mpr (eval_dvd (x:=t) b)
  rw [v,Int.natAbs_natCast] at e
  have d := s _ (by omega) e
  omega

lemma factors (s : Rough L n) (v : eval t (input A Q R)=(n:ℤ)) (b : Actual t A Q R) :
    (L:ℤ)< eval t A ∧ (L:ℤ)< eval t Q ∧ (R=1 ∨ (L:ℤ)< eval t R) :=
  ⟨large s v SigmaTide.left b.a,large s v SigmaTide.mid ((by decide : (2:ℤ)≤3).trans b.q),
    b.rr.imp_right fun e => large s v SigmaTide.last ((by decide : (2:ℤ)≤3).trans e.2)⟩

lemma pair_support (a : k.Prime) (q : j.Prime) (e : n=k*j^2)
    {r : ℕ} (v : r.Prime) (b : r∣n) : r=k ∨ r=j := by
  rw [e] at b
  rcases v.dvd_mul.mp b with h|h
  · exact .inl (((Nat.dvd_prime a).mp h).resolve_left v.ne_one)
  exact .inr (((Nat.dvd_prime q).mp (v.dvd_of_dvd_pow h)).resolve_left v.ne_one)

#print axioms large
#print axioms factors
#print axioms pair_support
end
end SigmaKeel
