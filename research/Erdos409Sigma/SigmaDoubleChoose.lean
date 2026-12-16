import SigmaDoubleBad

/-! Select one of two disjoint prime bands so that any admissible affine modulus in the selected band gives a fixed gain. -/

namespace SigmaDouble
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
variable {u : Ultrafilter ℕ} {N a q b r : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : ℕ → ℚ} {k m n D K : ℕ} {ε : ℝ} {B : ℕ → ℝ}

def profitable (u : Ultrafilter ℕ) (N a q r : ℕ → ℕ) (x y z : ℕ → ℚ) (ε : ℝ) (k K : ℕ) :=
  ∀ᶠ i in u,∀ M,Band (N i) k K M → ε*rate N i < reward M (a i) (q i) (r i) (x i) (y i) (z i)

lemma choose_band (p : 0<ε)
    (v : ∀ᶠ i in u,Bad (N i) (a i) (q i) (b i) (r i) (x i) (y i) (z i)
      (B i) (ε*rate N i)) (P : ℕ → ℕ → Prop) (t : ∀ k,∃ K,P k K) :
    ∃ k K,P k K ∧ profitable u N a q r x y z ε k K := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have first : 1≤(k:ℝ)*ε := ((div_lt_iff₀ p).mp hk).le
  obtain ⟨K,h⟩ := t k
  by_cases d : profitable u N a q r x y z ε k K
  · exact ⟨k,K,h,d⟩
  let j := K+3+k
  have second : 1≤(j:ℝ)*ε :=
    first.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ j by dsimp [j];omega)) p.le)
  obtain ⟨R,e⟩ := t j
  refine ⟨j,R,e,?_⟩
  unfold profitable at d ⊢
  filter_upwards [v,Ultrafilter.eventually_not.mpr d] with i b h₁
  push Not at h₁
  obtain ⟨M,m,r⟩ := h₁
  intro T h₂
  exact b.gain (Nat.zero_lt_of_lt m.pos) (m.disjoint h₂ (by unfold j;omega))
    (m.close first) (h₂.close second) r

#print axioms choose_band
end
end SigmaDouble
