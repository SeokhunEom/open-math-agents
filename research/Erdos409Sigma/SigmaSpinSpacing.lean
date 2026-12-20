import SigmaSpinRatio

/-! Two different integers in the band cannot have the same norm ratio. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {A Q R s z : ℂ} {B C M H : ℝ}
variable {a b c x y : ℂ}
variable {L i j p q r : ℕ} {S : ℝ}

lemma displacement (h : 4< S) (g : Band S L p) (e : Near (S^(L+3)) x) :
    (p:ℝ) * |‖x‖-1| < 1/4 := by
  have s : 0< S := by linarith
  have b := mul_le_mul_of_nonneg_right g.2 (abs_nonneg (‖x‖-1))
  unfold Near gap at e
  rw [pow_succ S (L+2),mul_right_comm] at e
  nlinarith [show 0< S^(L+2) by positivity]

lemma cross_gap (h : 4< S) (g : Band S L p) (e : Near (S^(L+3)) x) :
    |(p:ℝ)*‖x‖-p|<1/4 := by
  rw [show (p:ℝ)*‖x‖-p=(p:ℝ)*(‖x‖-1) by ring,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact displacement h g e

lemma spacing (h : 4< S) (g : Band S L p) (k : Band S L q)
    (e : Near (S^(L+3)) x) (f : Near (S^(L+3)) y) (w : ratio p x=ratio q y) :
    p=q := by
  have u : 0<‖x‖ := by linarith [(radius h e).1]
  have v : 0<‖y‖ := by linarith [(radius h f).1]
  have j := (div_eq_div_iff u.ne' v.ne').mp w
  obtain ⟨a,b⟩ := abs_lt.mp (cross_gap h g f)
  obtain ⟨c,d⟩ := abs_lt.mp (cross_gap h k e)
  rcases lt_trichotomy p q with t|t|t
  · have r : (p:ℝ)+1 ≤ q := by exact_mod_cast (Nat.succ_le_of_lt t)
    linarith
  · exact t
  have r : (q:ℝ)+1 ≤ p := by exact_mod_cast (Nat.succ_le_of_lt t)
  linarith

#print axioms displacement
#print axioms cross_gap
#print axioms spacing
end
end SigmaSpin
