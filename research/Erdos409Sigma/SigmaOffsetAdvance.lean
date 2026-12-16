import SigmaOffsetExact

/-! Produce the next jump and the next small integral model at the same time. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
open SigmaAffineLift.Change
variable {R a b : ℤ} {K i N : ℕ} {U V : ℕ → ℤ} {L : ℕ → Change} {A₀ Q₀ : ℕ → ℕ}
set_option exponentiation.threshold 5000
variable {x₀ c s : ℤ} {j k : ℕ} {f g : Fin 4 → ℤ}

def liftDelta (x : ℤ) (f : Fin 4 → ℤ) := delta (graph x f)

lemma degree (x : ℤ) (f : Fin 4 → ℤ) (v : x ≠ 0) : (graph x f).natDegree ≤ 3 := by
  have e : (x:ℚ) ≠ 0 := by exact_mod_cast v
  rw [graph,natDegree_mul_C (inv_ne_zero e),
    natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) (Int.cast_injective (α:=ℚ))]
  exact cubic_deg _

lemma Local.advance (l : Local R k q a x₀ f) (t : k+20 < 2048) (u : Row q a r b)
    (y : Sample R q a) (z : Sample R r b) (s₀ : |r-q| ≤ R) :
    ∃ g,Local R (k+20) r b x₀ g ∧ Jump (liftDelta x₀ f) (liftDelta x₀ g) ((q:ℚ)-r) := by
  have w : Size R 1 (q-r) := ⟨y.big,by rw [pow_one,abs_sub_comm];exact s₀⟩
  obtain ⟨i,j,d⟩ := l.next t u z.base w
  exact ⟨_,d,at_odd (degree _ f l.ne) (degree _ _ l.ne) y.odd z.odd
    (exact_matches i j l.ne)⟩

#print axioms degree
#print axioms Local.advance
end
end SigmaOffset
