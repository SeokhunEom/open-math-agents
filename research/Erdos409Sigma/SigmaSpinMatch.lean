import SigmaSpinExponents

/-! Transform homogeneous arithmetic identities into constraints on the two norm ratios. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {A Q R s z : ℂ} {B C M H : ℝ}
variable {a b c x y : ℂ}
variable {L i j p q r : ℕ} {S : ℝ}

def Linked (L p q : ℕ) (x y : ℂ) :=
  ∃ i j : ℕ, 0< i ∧ 0< j ∧ 3*i≤ L ∧ 3*j≤ L ∧
    ((p:ℂ)^i*y^j=x^i*(q:ℂ)^j ∨ (p:ℂ)^i*(q:ℂ)^j=x^i*y^j)

lemma links (x₀ : 0<‖x‖) (y₀ : 0<‖y‖)
    (h : (p:ℂ)^i*y^j=x^i*(q:ℂ)^j ∨ (p:ℂ)^i*(q:ℂ)^j=x^i*y^j) :
    ratio p x ^ i=ratio q y ^ j ∨ ratio p x ^ i*ratio q y ^ j=1 := by
  unfold ratio
  rw [div_pow,div_pow]
  rcases h with h|h
  · left
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm ((q:ℝ)^j)]
    simpa only [norm_mul,norm_pow,Complex.norm_natCast] using congrArg norm h
  right
  rw [div_mul_div_comm,div_eq_one_iff_eq (by positivity)]
  simpa only [norm_mul,norm_pow,Complex.norm_natCast] using congrArg norm h

lemma distinct (h : 4< S) (g : Band S L p) (k : Band S L q) (w : Linked L p q x y)
    (e : Near (S^(L+3)) x) (f : Near (S^(L+3)) y) : p=q := by
  obtain ⟨i,j,a,b,m,n,z⟩ := w
  apply spacing h g k e f
  have x₀ : 0<‖x‖ := by linarith [(radius h e).1]
  have y₀ : 0<‖y‖ := by linarith [(radius h f).1]
  exact matching (by linarith : 1< S) (span_ratio h g e) (span_ratio h k f)
    a b m n (links x₀ y₀ z)

#print axioms links
#print axioms distinct
end
end SigmaSpin
