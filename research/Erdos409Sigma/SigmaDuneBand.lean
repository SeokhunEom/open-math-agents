import SigmaDuneCollect

/-! Find an affine selection band where every admissible modulus costs less than the requested error. -/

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

structure Limited (u : Ultrafilter ℕ) (N : ℕ → ℕ) (h : ℕ → Place ℚ → ℝ) : Prop where
  light : ∀ᶠ i in u,Light (h i)
  nn : ∀ᶠ i in u,∀ v,0≤ h i v
  bound : ∃ C : ℝ,∀ᶠ i in u,mean (h i)≤ C*rate N i

lemma Limited.find (a : Limited u N h) (l : Tendsto N u atTop) (e : 0<ε) :
    ∃ k K,Rule k K ∧ 1≤(k:ℝ)*ε ∧
      ∀ᶠ i in u,∀ M,Band (N i) k K M → cut (h i) M≤ε*rate N i := by
  by_contra z
  push Not at z
  have g : Miss N u h ε := by
    intro d
    obtain ⟨p,b⟩ := exists_nat_gt (1/ε)
    let k := d+1+p
    have t : 1≤(k:ℝ)*ε := ((div_lt_iff₀ e).mp b).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show p≤ k by unfold k;omega)) e.le)
    obtain ⟨K,s⟩ : ∃ K,Rule k K := SigmaSieveHash.affine_selection true (by decide) 6 k
    refine ⟨k,K,by unfold k;omega,?_⟩
    exact z k K s t
  obtain ⟨C,v⟩ := a.bound
  obtain ⟨r,b⟩ := exists_nat_gt (C/ε)
  obtain ⟨d,m⟩ := g.collect a.light r
  obtain ⟨i,⟨⟨⟨⟨M,_,t⟩,r₀⟩,u₁⟩,u₂⟩,n⟩ :=
    ((((m.and v).and a.nn).and a.light).and ((rate_top l).eventually (eventually_gt_atTop 0))).exists
  have q := t.trans ((cut_le u₂.hasMean u₁ M).trans r₀)
  rw [←mul_assoc] at q
  exact (mul_lt_mul_of_pos_right ((div_lt_iff₀ e).mp b) n).not_ge q

#print axioms Limited.find
end
end SigmaDune
