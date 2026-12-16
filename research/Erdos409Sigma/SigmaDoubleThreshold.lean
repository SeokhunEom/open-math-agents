import SigmaDoubleChoose

/-! Turn the failure of a height bound into a violation with one fixed positive tolerance. -/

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
variable {x y z : U u} {k m n D K : ℕ} {ε : ℝ} {B : ℕ → ℝ}
open SigmaThreeMin (Step)

lemma threshold (h : ¬ boundedHeight l B z) :
    ∃ ε : ℝ,0<ε ∧ ∀ᶠ i in u,¬ (den (z.rep i)≤22*(ε*rate N i) ∧
      height (z.rep i)≤B i+22*(ε*rate N i)) := by
  by_contra v
  have g (c : ℝ) (p : 0<c) :
      ∀ᶠ i in u,den (z.rep i)≤c*rate N i ∧ height (z.rep i)≤B i+c*rate N i := by
    by_contra t
    apply v
    refine ⟨c/22,by positivity,?_⟩
    filter_upwards [Ultrafilter.eventually_not.mpr t] with i hi
    rwa [show (22:ℝ)*(c/22*rate N i)=c*rate N i by ring]
  apply h
  refine ⟨?_,?_⟩
  · intro c p
    filter_upwards [g c p] with i h
    rw [←den_eq]
    exact h.1
  intro c p
  filter_upwards [g c p] with i h using sub_le_iff_le_add'.mpr h.2

lemma bounds (h : boundedHeight l B x) (p : 0<ε) :
    ∀ᶠ i in u,den (x.rep i) ≤ ε*rate N i ∧ height (x.rep i) ≤ B i+ε*rate N i := by
  filter_upwards [mem_regular.mp h.1 ε p,h.2 ε p] with i h e
  rw [den_eq]
  exact ⟨h,sub_le_iff_le_add'.mp e⟩

lemma nat_bound (h : boundedHeight l (rate N) (variableAt u a)) (p : 0<ε)
    (d : ∀ᶠ i in u,0<a i) :
    ∀ᶠ i in u,log (a i)≤rate N i+ε*rate N i := by
  filter_upwards [fits_mk.mp h.2 ε p,d] with i g e
  rw [log_nat e.ne'] at g
  exact sub_le_iff_le_add'.mp g

#print axioms threshold
#print axioms bounds
#print axioms nat_bound
end
end SigmaDouble
