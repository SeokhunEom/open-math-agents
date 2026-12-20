import SigmaDuneMask

/-! Each new band can be chosen disjoint from the preceding prime divisors. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)
variable {J I A : Type} {a q r M n k K d w : ℕ} {v : Place ℚ}
variable {p b : Place ℚ → ℝ} {ε C B : ℝ}
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {h : ℕ → Place ℚ → ℝ}

def High (n d M : ℕ) := 0< M ∧ ∀ j : ℕ,j.Prime → j∣M → n≤ j^d

lemma High.join (e : High n d M) (t : Band n k K r) :
    High n (max d (K+2)) (M*r) := by
  refine ⟨Nat.mul_pos e.1 (by have := t.pos;omega),?_⟩
  intro j hj y
  rcases (hj.dvd_mul.mp y) with g|g
  · exact (e.2 j hj g).trans (Nat.pow_le_pow_right hj.pos (le_max_left ..))
  exact (t.factors _ hj g).1.trans (Nat.pow_le_pow_right hj.pos (le_max_right ..))

lemma High.coprime (e : High n d M) (t : Band n k K r) (y : d< k) : M.Coprime r := by
  apply Nat.coprime_of_dvd
  intro j hj v w
  exact (Nat.pow_lt_pow_right hj.one_lt y).not_ge
    ((t.factors _ hj w).2.trans (e.2 _ hj v))

#print axioms High.join
#print axioms High.coprime
end
end SigmaDune
