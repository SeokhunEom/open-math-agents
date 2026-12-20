import SigmaCoarseRing

/-! Discrete sizes for rational p-adic norms. -/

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

def order (p : ℕ) (x : ℚ) := (-padicValRat p x).toNat

lemma norm_inv (x : ℚ) : padicNorm p x⁻¹=(padicNorm p x)⁻¹ := by
  rw [←one_div,padicNorm.div,padicNorm.one,one_div]

lemma norm_pow (x : ℚ) (n : ℕ) : padicNorm p (x^n)=(padicNorm p x)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,padicNorm.mul,ih]

lemma exact_power (x : ℚ) (h : 1<padicNorm p x) :
    padicNorm p x=(p:ℚ)^order p x := by
  have e : x≠0 := by rintro rfl;rw [padicNorm.zero] at h;exact not_lt_of_ge zero_le_one h
  rw [padicNorm.eq_zpow_of_nonzero e] at h ⊢
  have t : 0≤ -padicValRat p x := by
    by_contra! t
    exact h.not_ge (zpow_le_one_of_nonpos₀ (one_le p) t.le)
  rw [order,←zpow_natCast,Int.toNat_of_nonneg t]

lemma upper (p : ℕ) [Fact p.Prime] (x : ℚ) : padicNorm p x≤(p:ℚ)^order p x := by
  rcases le_or_gt (padicNorm p x) 1 with h|h
  · exact h.trans (one_le_pow₀ (one_le p))
  exact (exact_power x h).le

lemma power (n : ℕ) : padicNorm p ((p:ℚ)^n)=((p:ℚ)^n)⁻¹ := by
  rw [norm_pow,padicNorm.padicNorm_p_of_prime,inv_pow]

#print axioms norm_inv
#print axioms norm_pow
#print axioms exact_power
#print axioms upper
#print axioms power
end
end SigmaCoarse
