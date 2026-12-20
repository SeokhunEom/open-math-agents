import SigmaSpinPair

/-! On a balanced scale a coordinate near the unit circle records its original integer. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {A Q R s z : ℂ} {B C M H : ℝ}
variable {a b c x y : ℂ}
variable {L i j p q r : ℕ} {S : ℝ}

def Band (S : ℝ) (L p : ℕ) := S^(L+1)≤(p:ℝ) ∧ (p:ℝ)≤ S^(L+2)
def ratio (p : ℕ) (z : ℂ) := (p:ℝ)/‖z‖

lemma radius (h : 4< S) (e : Near (S^(L+3)) z) : 1/2 < ‖z‖ ∧ ‖z‖ < 2 := by
  have b : S≤ S^(L+3) := le_self_pow₀ (by linarith) (by omega)
  have a : gap z < 1/2 := by
    unfold Near at e
    by_contra! w
    linarith [mul_le_mul_of_nonneg_left w (by linarith : 0≤ S^(L+3))]
  unfold gap at a
  rw [abs_lt] at a
  constructor <;> linarith

lemma span_ratio (h : 4< S) (g : Band S L p) (e : Near (S^(L+3)) z) :
    S^L < ratio p z ∧ ratio p z < S^(L+3) := by
  have hs : 0< S := by linarith
  obtain ⟨u,v⟩ := radius h e
  obtain ⟨s,t⟩ := g
  unfold ratio
  have a : 0<‖z‖ := by linarith
  rw [lt_div_iff₀ a,div_lt_iff₀ a]
  constructor
  · apply lt_of_lt_of_le _ s
    rw [pow_succ]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  refine t.trans_lt ?_
  rw [show L+3=L+2+1 by rfl,pow_succ S (L+2),mul_assoc]
  exact lt_mul_of_one_lt_right (by positivity) (by nlinarith)

#print axioms radius
#print axioms span_ratio
end
end SigmaSpin
