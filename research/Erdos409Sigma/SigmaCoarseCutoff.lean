import SigmaCoarseFading

/-! All logarithmically negligible precision requests lie below the cap. -/

namespace SigmaCoarse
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
open SigmaTables (Broad constants plain atIndex)
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}

lemma Light.narrow (v : Light p u N j) : Dash u N j := by
  have e : Dash u N (fun i => p^j i) := v
  exact e.mono (.of_forall fun i =>
    (Nat.lt_pow_self (n:=j i) (Fact.out : p.Prime).one_lt).le)

lemma cutoff (l : Tendsto N u atTop) (p : ℕ) [Fact p.Prime] :
    Fading p u N (fun i => (p:ℚ)^N i) := by
  intro j h
  filter_upwards [h.narrow.succ l 1] with i s
  simp only [Pi.add_apply,Pi.one_apply,pow_one] at s
  rw [power]
  have t : (1:ℚ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact (inv_lt_inv₀ (positive p _) (positive p _)).mpr (pow_lt_pow_right₀ t s)

#print axioms Light.narrow
#print axioms cutoff
end
end SigmaCoarse
