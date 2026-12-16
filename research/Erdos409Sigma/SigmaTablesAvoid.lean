import SigmaTablesRelation

/-! Generic tuples avoid a logarithmic number of bounded-degree equations, with arbitrary coefficients. -/

namespace SigmaTables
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
open MvPolynomial SigmaPaint
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ}
variable {f : ℕ → H → ℕ} {p : MvPolynomial H ℚ} {V : ℕ → Finset (MvPolynomial H ℚ)}

lemma log_tables (L m k : ℕ) :
    ∀ᶠ n : ℕ in atTop,(L*(Nat.log 2 (n^(m+1))+1))^k ≤ n := by
  obtain ⟨D,h⟩ := SigmaSieve.log_small (k*2*(m+1))
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop (L^(k*2))] with n hn v
  have r := h (n^(m+1))
    (hn.trans (Nat.le_self_pow (Nat.succ_ne_zero m) _))
  rw [pow_mul] at r
  have b := (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero m)).mp r
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _)
  rw [←pow_mul,mul_pow,pow_two n]
  exact Nat.mul_le_mul v b

lemma avoid (g : AlgebraicIndependent (lookup l plain) (coords u f))
    (r : ∀ᶠ n : ℕ in atTop,(V n).card≤L*(Nat.log 2 (n^(m+1))+1))
    (v : ∀ᶠ n : ℕ in atTop,∀ p∈V n,p≠0 ∧ p∈restrictDegree H ℚ d) :
    ∀ᶠ i in u,∀ p∈V (N i),aeval (point (f i)) p≠0 := by
  by_contra no
  let C := fun i p => p∈V (N i) ∧ aeval (point (f i)) p=0
  let P := fun i => if e : ∃ p,C i p then e.choose else 0
  have hit : ∀ᶠ i in u,C i (P i) := by
    filter_upwards [Ultrafilter.eventually_not.mpr no] with i h
    push Not at h
    have t : ∃ p,C i p := h
    unfold P
    rw [dite_eq_left t]
    exact t.choose_spec
  have s : Small u N plain P := by
    intro k
    refine ⟨fun n _ => V n,?_,hit.mono fun _ h => h.1⟩
    filter_upwards [r,log_tables L m k] with n h j
    exact fun _ => (Nat.pow_le_pow_left h _).trans j
  apply no_relation (d:=d) g s
  filter_upwards [hit,l.eventually v] with i ⟨hi,e⟩ h
  exact ⟨(h _ hi).2,(h _ hi).1,e⟩

#print axioms log_tables
#print axioms avoid
end
end SigmaTables
