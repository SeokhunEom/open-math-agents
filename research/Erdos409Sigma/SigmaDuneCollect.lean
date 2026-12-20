import SigmaDuneFactors

/-! Large losses in every sufficiently remote band would give an arbitrarily large aggregate loss. -/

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

def Miss (N : ℕ → ℕ) (u : Ultrafilter ℕ) (h : ℕ → Place ℚ → ℝ) (ε : ℝ) :=
  ∀ d : ℕ,∃ k K,d< k ∧ ∀ᶠ i in u,∃ M,Band (N i) k K M ∧ ε*rate N i< cut (h i) M

lemma Miss.collect (a : Miss N u h ε) (t : ∀ᶠ i in u,Light (h i)) (r : ℕ) :
    ∃ d,∀ᶠ i in u,∃ M,High (N i) d M ∧ (r:ℝ)*(ε*rate N i)≤ cut (h i) M := by
  induction r with
  | zero =>
    refine ⟨0,.of_forall fun i => ⟨1,⟨zero_lt_one,fun j p g => (p.not_dvd_one g).elim⟩,?_⟩⟩
    have f : trim (h i) 1=fun _ => 0 := by
      funext v
      cases v <;> simp [trim,hit]
    simp [cut,f,mean_zero]
  | succ r ih =>
    obtain ⟨d,g⟩ := ih
    obtain ⟨k,K,b,j⟩ := a d
    refine ⟨max d (K+2),?_⟩
    filter_upwards [g,j,t] with i l p q
    obtain ⟨M,w,y⟩ := l
    obtain ⟨z,u,v⟩ := p
    refine ⟨M*z,w.join u,?_⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add y v.le).trans (add_cut q w.1 (Nat.zero_lt_of_lt u.pos) (w.coprime u b))

#print axioms Miss.collect
end
end SigmaDune
