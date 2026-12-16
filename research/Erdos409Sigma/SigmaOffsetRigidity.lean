import SigmaOffsetFour

/-! Four identities with even integral translations force the first polynomial to be exactly the negative identity. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
variable {u v g h : Delta}

lemma at_odd (p : A.natDegree ≤ 3) (s : B.natDegree ≤ 3) (o : Odd q) (l : Odd r)
    (h : Matches A B q r 1) : Jump (delta A) (delta B) ((q:ℚ)-r) := by
  apply jump
  · have n : 2 ∣ q-r := by
      rw [Int.odd_iff] at o l
      omega
    obtain ⟨d,e⟩ := n
    rw [←Int.cast_sub,e,Int.cast_mul,padicNorm.mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _))
      (by simpa using (padicNorm.padicNorm_p_lt_one_of_prime (p:=2)))
  intro z
  rw [delta_eval p,delta_eval s,show z-((q:ℚ)-r)=1*(z-q)+r by ring]
  exact h _

theorem rigid (F : ℕ → ℚ[X]) (U : ℕ → ℤ) (d : ∀ i ≤ 4,(F i).natDegree ≤ 3)
    (o : ∀ i ≤ 4,Odd (U i)) (h : ∀ i < 4,Matches (F i) (F (i+1)) (U i) (U (i+1)) 1) :
    F 0 = -X := by
  have t (i : ℕ) (e : i < 4) := at_odd (d _ e.le) (d _ e) (o _ e.le) (o _ e) (h i e)
  apply Polynomial.funext
  intro x
  rw [eval_neg,eval_X,←delta_eval (d 0 (by decide))]
  exact four (t 0 (by decide)) (t 1 (by decide)) (t 2 (by decide)) (t 3 (by decide)) x

#print axioms at_odd
#print axioms rigid
end
end SigmaOffset
