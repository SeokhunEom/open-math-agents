import SigmaSharpSelection
import SigmaSharpDivisors

/-! If every eligible band has a poor modulus, the same denominator must absorb arbitrarily many disjoint factors. -/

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
variable {u : Ultrafilter ℕ} {N a q b r : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : ℕ → ℚ} {k m n D K : ℕ} {ε : ℝ} {B : ℕ → ℝ}
open SigmaDouble

def WidePay (u : Ultrafilter ℕ) (N a q r : ℕ → ℕ) (x y z : ℕ → ℚ) (ε : ℝ) :=
  ∃ k K,Rule k K ∧ pays u N a q r x y z ε k K

lemma gather (e : 0<ε)
    (p : ∀ᶠ i in u,3*ε*rate N i < price (a i) (q i) (r i) (x i) (y i) (z i)+rate N i)
    (h : ¬WidePay u N a q r x y z ε) :
    ∀ (m k : ℕ),∀ᶠ i in u,sliced (N i) (z i) k (m*ε*rate N i) := by
  intro m
  induction m with
  | zero =>
    intro k
    filter_upwards with i
    exact ⟨1,one_dvd _,fun p hp t => (hp.not_dvd_one t).elim,by simp⟩
  | succ m ih =>
    intro k
    obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
    let j := k+d
    obtain ⟨K,w⟩ := SigmaSieveHash.affine_selection true (by decide) 6 j
    have t : ¬pays u N a q r x y z ε j K := fun b => h ⟨j,K,w,b⟩
    have v : 1 ≤ (j:ℝ)*ε := ((div_lt_iff₀ e).mp
      (hd.trans_le (by exact_mod_cast (show d≤j by unfold j;omega)))).le
    unfold pays at t
    filter_upwards [p,ih (K+3+j),Ultrafilter.eventually_not.mpr t] with i pi m' f
    push Not at f
    obtain ⟨M,H,G⟩ := f
    have s : ε*rate N i ≤ log (cut M (z i)) := by
      have L := H.close v
      unfold income at G
      unfold rate at pi G ⊢
      linarith only [L,pi,G]
    obtain ⟨D,b,a,t⟩ := extend H m' s
    exact ⟨D,b,fun p g e => (Nat.pow_le_pow_right g.pos
      (show k≤j by dsimp [j];omega)).trans (a p g e),by
        rw [Nat.cast_succ]; linarith only [t]⟩

#print axioms gather
end
end SigmaSharp
