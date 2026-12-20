import SigmaPeakBounds

/-! The coefficient size of a transition tensor is bounded by its projected output norms. -/

namespace SigmaPeak
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}

omit [Fintype I] in
lemma equation_bound (h : 1≤B) (s : 1≤c) (t : 1≤d)
    (u : Box p o B) (v : Box p a B) (w : Box p q B)
    (g : Box p b (B*c)) (l : Box p r (B*d)) :
    Box p (equation o a q b r) (B^3*(c*d*d)) := by
  have x : 1≤c*d*d := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le s t) t
  have y : B*B*B ≤ B^3*(c*d*d) := by
    rw [show B*B*B=B^3 by ring]
    exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans h) _) x
  have inc {f : Cube I → ℚ} (e : Box p f (B*B*B)) : Box p f (B^3*(c*d*d)) :=
    fun i => (e i).trans y
  have a₀ := v.add u
  have b₀ : Box p (tensor b r r) (B^3*(c*d*d)) := by
    rw [show B^3*(c*d*d)=B*c*(B*d)*(B*d) by ring]
    exact g.tri l l
  exact (b₀.add (inc (u.tri u u))).sub (inc (((a₀.tri w w).add (a₀.tri w u)).add (a₀.tri u u)))

#print axioms equation_bound
end
end SigmaPeak
