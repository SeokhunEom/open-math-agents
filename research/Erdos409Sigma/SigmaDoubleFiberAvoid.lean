import SigmaDoubleFiber

/-! Generic inputs avoid small polynomial lists in each label fiber. -/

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
open MvPolynomial SigmaPaint SigmaTables
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ} {c : ℕ → J}
variable {f : ℕ → H → ℕ} {V : ℕ → J → Finset (MvPolynomial H ℚ)}

lemma fiber_avoid (g : AlgebraicIndependent (lookup l plain) (coords u f))
    (s : Small u N plain c)
    (r : ∀ᶠ n : ℕ in atTop,∀ j,(V n j).card≤L*(Nat.log 2 (n^(m+1))+1))
    (v : ∀ᶠ n : ℕ in atTop,∀ j,∀ p∈V n j,p≠0 ∧ p∈restrictDegree H ℚ d) :
    ∀ᶠ i in u,∀ p∈V (N i) (c i),aeval (point (f i)) p≠0 := by
  by_contra no
  let C := fun i p => p∈V (N i) (c i) ∧ aeval (point (f i)) p=0
  let P := fun i => if e : ∃ p,C i p then e.choose else 0
  have hit : ∀ᶠ i in u,C i (P i) := by
    filter_upwards [Ultrafilter.eventually_not.mpr no] with i h
    push Not at h
    have t : ∃ p,C i p := h
    unfold P
    rw [dite_eq_left t]
    exact t.choose_spec
  have j : Small u N plain P := by
    refine branch s V (fun k _ => ?_) (hit.mono fun _ h => h.1)
    filter_upwards [r,log_tables L m k] with n h z
    exact fun t => (Nat.pow_le_pow_left (h t) _).trans z
  apply no_relation (d:=d) g j
  filter_upwards [hit,l.eventually v] with i ⟨hi,e⟩ h
  exact ⟨(h _ _ hi).2,(h _ _ hi).1,e⟩

#print axioms fiber_avoid
end
end SigmaDouble
