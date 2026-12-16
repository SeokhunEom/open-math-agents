import SigmaRecurrenceQuasiPolynomial

/-! A logarithmic number of tested shifts suffices for the subset sum argument. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}
variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}
open SigmaTranslatedPrime (state phi Large Cycle)
variable {F G : ℚ[X]} {A Q : ℕ → ℚ[X]} {i j : ℕ}

def width (d B : ℕ) := 2*d*(Nat.log 2 B+1)

lemma fit_width (d : ℕ) (p : 0 < d) :
    ∀ᶠ B : ℕ in Filter.atTop,(width d B*B+1)^d < 2^width d B := by
  obtain ⟨M,t⟩ := SigmaSieve.log_small 2
  filter_upwards [Filter.eventually_ge_atTop M,Filter.eventually_ge_atTop (2^(2*d))] with B h v
  have r := Nat.log_mono_right (b:=2) v
  rw [Nat.log_pow (by decide)] at r
  let n := Nat.log 2 B+1
  have m : width d B ≤ B := (Nat.mul_le_mul_right n
    (r.trans (Nat.le_succ _))).trans (by rw [←sq];exact t B h)
  have e : width d B*B+1 < (2^n)^2 := by
    have k : B+1 ≤ 2^n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
    have b : 0 < B := lt_of_lt_of_le (by positivity) v
    exact lt_of_lt_of_le (by nlinarith : width d B*B+1 < (B+1)^2) (Nat.pow_le_pow_left k _)
  apply (Nat.pow_lt_pow_left e p.ne').trans_eq
  rw [←pow_mul,←pow_mul,show n*(2*d)=width d B by unfold width n;ring]

#print axioms fit_width
end
end SigmaRecurrence
