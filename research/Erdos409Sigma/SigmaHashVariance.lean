import SigmaHashCentered

/-! Bound the total squared deviation using only an upper bound on the size of one residue cell. -/

namespace SigmaHash
noncomputable section
open Finset
open scoped Classical
variable {Ω I R T H : Type} [Fintype Ω] {p : ℕ}

variable {Y : Ω → I → Prop} {r : I → R}

def err (p : ℕ) (Y : Ω → I → Prop) (S : Finset I) (w : Ω) : ℤ :=
  (p:ℤ)*(S.filter (Y w)).card - S.card

omit [Fintype Ω] in
lemma err_sum (p : ℕ) (Y : Ω → I → Prop) (S : Finset I) (w : Ω) :
    err p Y S w = ∑ i ∈ S, centered p Y i w := by
  simp only [centered,hit,sum_sub_distrib,←mul_sum,←sum_filter,sum_const,
    nsmul_eq_mul,mul_one,err]

lemma variance (h : Trial p Y r) (B : ℕ) (S : Finset I)
    (b : ∀ i ∈ S, (S.filter fun j => r i = r j).card ≤ B) :
    ∑ w, (err p Y S w)^2 ≤ (Fintype.card Ω:ℤ)*(p*S.card*(B:ℤ)) := by
  have row (i) (u : i ∈ S) : ∑ j ∈ S, ∑ w, centered p Y i w * centered p Y j w ≤
      (B:ℤ)*((p:ℤ)*Fintype.card Ω) := by
    refine (sum_le_sum (fun j _ => bound h i j)).trans ?_
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast b i u) (by positivity)
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ w, centered p Y i w * centered p Y j w := by
      simp only [err_sum,sq,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp only [mul_comm]
    _ ≤ ∑ _i ∈ S, (B:ℤ)*((p:ℤ)*Fintype.card Ω) := sum_le_sum row
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

#print axioms err_sum
#print axioms variance
end
end SigmaHash
