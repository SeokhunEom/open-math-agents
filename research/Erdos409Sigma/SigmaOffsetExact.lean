import SigmaOffsetDigits

/-! The integral expansion with vanishing remainders gives a global rational identity. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
open SigmaAffineLift.Change
variable {R a b : ℤ} {K i N : ℕ} {U V : ℕ → ℤ} {L : ℕ → Change} {A₀ Q₀ : ℕ → ℕ}
set_option exponentiation.threshold 5000
variable {x₀ c s : ℤ} {j k : ℕ} {f g : Fin 4 → ℤ}
variable {p : Quint}

lemma exact_expansion (i : (poly x₀ f).rem0 s=0) (j : (poly x₀ f).rem1 s=0) :
    (cubic f+C x₀)*H-C x₀=(cubic ((poly x₀ f).quotient s)).comp
      (X-C s)*(X-C s)^2 := by
  apply Polynomial.funext
  intro t
  simp only [eval_comp,eval_mul,eval_add,eval_sub,eval_pow,eval_C,eval_X,eval_one,H]
  have v := expand x₀ s (t-s) f
  rw [sub_add_cancel,i,j,zero_mul,zero_add,zero_add] at v
  exact v

lemma exact_matches (i : (poly x₀ f).rem0 (q-r)=0) (j : (poly x₀ f).rem1 (q-r)=0)
    (h : x₀ ≠ 0) :
    Matches (graph x₀ f) (graph x₀ ((poly x₀ f).quotient (q-r))) q r 1 := by
  intro t
  have v := congrArg (atRat t) (exact_expansion i j)
  have p (P : ℤ[X]) (w : ℤ) : atRat t (P.comp (X-C w))=atRat (t-w) P := by
    simp [atRat,map_comp,eval_comp]
  rw [map_mul (atRat t) _ ((X-C (q-r))^2),p] at v
  simp only [map_sub,map_add,map_mul,map_pow,map_one,atRat_C,atRat_X,H,Int.cast_sub,
    graph_clear h] at v
  apply mul_left_cancel₀ (show (x₀:ℚ) ≠ 0 by exact_mod_cast h)
  rw [show 1*(t-q)+r=t-((q:ℚ)-r) by ring]
  linear_combination v

#print axioms exact_expansion
#print axioms exact_matches
end
end SigmaOffset
