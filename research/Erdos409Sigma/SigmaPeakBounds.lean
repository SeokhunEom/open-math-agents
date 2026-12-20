import SigmaPeakMaximum

/-! Nonarchimedean bounds for finite rows and a single dominant summand. -/

namespace SigmaPeak
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}

def Box (p : ℕ) (e : I → ℚ) (c : ℚ) := ∀ i,padicNorm p (e i)≤c

lemma bound {s t : ℚ} (h : padicNorm p s ≤ c) (u : padicNorm p t ≤ c) :
    padicNorm p (s+t) ≤ c :=
  padicNorm.nonarchimedean.trans (max_le h u)

lemma subBound {s t : ℚ} (h : padicNorm p s ≤ c) (u : padicNorm p t ≤ c) :
    padicNorm p (s-t) ≤ c := by
  rw [sub_eq_add_neg]
  exact bound h (by simpa using u)

omit [Fintype I] in
lemma Box.add (u : Box p e c) (v : Box p f c) : Box p (e+f) c :=
  fun i => bound (u i) (v i)

omit [Fintype I] in
lemma Box.sub (u : Box p e c) (v : Box p f c) : Box p (e-f) c :=
  fun i => subBound (u i) (v i)

omit [Fintype I] in
lemma Box.tri {t : ℚ} (u : Box p e c) (v : Box p f d) (w : Box p g t) :
    Box p (tensor e f g) (c*d*t) := by
  intro i
  simp only [tensor,padicNorm.mul]
  have k := u i.1
  have l := v i.2.1
  have j := w i.2.2
  exact mul_le_mul (mul_le_mul k l (padicNorm.nonneg _)
    ((padicNorm.nonneg _).trans k)) j (padicNorm.nonneg _)
    (mul_nonneg ((padicNorm.nonneg _).trans k) ((padicNorm.nonneg _).trans l))

lemma box_form (u : Box p e c) (v : Box p f d) (s : 0≤c) (t : 0≤d) :
    padicNorm p (form e f) ≤ c*d := by
  apply padicNorm.sum_le' _ (mul_nonneg s t)
  intro i _
  rw [padicNorm.mul]
  exact mul_le_mul (u i) (v i) (padicNorm.nonneg _) s

#print axioms bound
#print axioms subBound
#print axioms Box.add
#print axioms Box.sub
#print axioms Box.tri
#print axioms box_form
end
end SigmaPeak
