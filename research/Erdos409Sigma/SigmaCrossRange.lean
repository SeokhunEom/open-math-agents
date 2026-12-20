import SigmaCrossCost

/-! Every input interval shorter than the next prime uses a sublinear number of translates. -/

namespace SigmaCross
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Next Chain)
open SigmaTall (limit limit_spec high high_spec high_le)
variable {e d m n N M i j a q r b B x z h : ℕ}
variable {A Q : ℕ → ℕ} {S T : Finset ℕ}

lemma quotient (v : 0 < e) (p : 0 < N) (m : 0 < M) (t : B^(2*e) ≤ N)
    (s : r≤M*B) (b : x^e≤N^(e-1)*r^e) : x/M ≤ high (2*e) N/N := by
  rw [Nat.le_div_iff_mul_le p,high_spec (by omega)]
  have k : (x/M)^e ≤ N^(e-1)*B^e := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos m e)
    rw [←mul_pow,mul_assoc,mul_comm (B^e),←mul_pow M]
    exact (Nat.pow_le_pow_left (Nat.div_mul_le_self x M) _).trans
      (b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s e)))
  rw [mul_pow]
  have c : (x/M)^(2*e) ≤ N^((e-1)*2)*N := by
    have z := Nat.pow_le_pow_left k 2
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm e 2] at z
    exact z.trans (Nat.mul_le_mul_left _ t)
  apply (Nat.mul_le_mul_right _ c).trans
  rw [←pow_succ,←pow_add]
  exact Nat.pow_le_pow_right p (by omega)

def oriented (f : Bool) (p t : ℕ) := if f then (t,p) else (p,t)

def Pass (N M e p t : ℕ) (f : Bool) :=
  t/M≤high (2*e) N/N ∧ Next N M (oriented f p t).1 (oriented f p t).2

#print axioms quotient
end
end SigmaCross
