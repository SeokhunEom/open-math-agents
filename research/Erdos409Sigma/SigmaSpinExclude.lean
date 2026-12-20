import SigmaSpinScale

/-! An exact complex critical point cannot preserve the three pairwise weighted identities in a balanced band. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {A Q R s z : ℂ} {B C M H : ℝ}
variable {a b c x y : ℂ}
variable {L i j p q r : ℕ} {S : ℝ}

def threshold (s : ℂ) := constant (-2*(1+s)) 1 s

theorem exclude (h : 4< S) (t : 4≤ L) (e : threshold s< S) (y₀ : s≠0) (y₁ : 1+s≠0)
    (g : Band S L p) (k : Band S L q) (m : Band S L r)
    (i : p≠q) (j : p≠r) (l : q≠r)
    (u : Linked L p q A Q) (v : Linked L p r A R) (w : Linked L q r Q R)
    (f : source A Q R=source (p:ℂ) q r)
    (b : (A+1)*G Q*G R=1)
    (d : 2*(1+s)*(G Q*G R)^2=(Q+2)*G R+s*(R+2)*G Q) : False := by
  have z := full h t e g k m
  rw [←f] at z
  have a : (-2:ℂ)*(1+s)≠0 := mul_ne_zero (by norm_num) y₁
  have c : 1≤ S^(L+3) := one_le_pow₀ (by linarith)
  rcases pair b a one_ne_zero y₀ (weights b d) c z with ⟨β,γ⟩|⟨β,γ⟩|⟨β,γ⟩
  · exact i (distinct h g k u β γ)
  · exact j (distinct h g m v β γ)
  exact l (distinct h k m w β γ)

#print axioms exclude
end
end SigmaSpin
