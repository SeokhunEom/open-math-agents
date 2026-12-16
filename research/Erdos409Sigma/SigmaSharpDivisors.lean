import SigmaSharpLimit

/-! Gather denominator factors from disjoint prime ranges. -/

namespace SigmaSharp
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)
open SigmaTables (Broad plain coords input atIndex record)
open SigmaOrbit (boundedHeight)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : ℚ} {a q b r M T k m n D K : ℕ} {ε C B : ℝ}
open SigmaDouble
variable {w : ℕ}

def sliced (n : ℕ) (z : ℚ) (k : ℕ) (B : ℝ) : Prop :=
  ∃ D : ℕ,D ∣ z.den ∧ (∀ p : ℕ,p.Prime → p ∣ D → p^k ≤ n) ∧ B ≤ log D

lemma extend {C : ℝ} (h : Band n k K M) (s : sliced n z (K+3+k) B)
    (e : C ≤ log (cut M z)) : sliced n z k (C+B) := by
  obtain ⟨D,f,t,g⟩ := s
  have v : M.Coprime D := by
    apply Nat.coprime_of_dvd
    intro p hp a b
    exact (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt (show K+2<K+3+k by omega)))
      ((t p hp b).trans (h.factors _ hp a).1)
  have c : cut M z ∣ M := Nat.gcd_dvd_left ..
  have r := v.coprime_dvd_left c
  refine ⟨cut M z*D,r.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right ..) f,?_,?_⟩
  · intro p hp b
    rcases hp.dvd_mul.mp b with a|a
    · exact (h.factors p hp (a.trans c)).2
    exact (Nat.pow_le_pow_right hp.pos (by omega : k≤K+3+k)).trans (t p hp a)
  have tD := Nat.pos_of_dvd_of_pos f z.den_pos
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast (cut_pos M z).ne') (by positivity)]
  exact add_le_add e g

#print axioms extend
end
end SigmaSharp
