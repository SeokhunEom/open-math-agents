import SigmaShiftPowers

/-! Control of the integer exponent associated to a rational coefficient. -/

namespace SigmaShift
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
open SigmaProbes (sample lift lift_sample form_lift)
open SigmaCoarse
variable {q b₀ d : ℕ} {X Y : I → A p l} {e f g : I → U u} {r t : ℕ → ℕ}

lemma power_bound {x : ℚ} (v : padicNorm p x≤(p:ℚ)^d) :
    p^order p x ≤ p^d := by
  by_cases k : x=0
  · simp [k,order]
    exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have y := padicNorm.eq_zpow_of_nonzero (p:=p) k
  rw [y,←zpow_natCast] at v
  have t : (1:ℚ)< p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have i := (zpow_le_zpow_iff_right₀ t).mp v
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).one_le (by unfold order;omega)

lemma narrow (l : Tendsto N u atTop)
    (v : sh u p j * liftQ u a ∈ A p l)
    (w : ∀ᶠ i in u,(p^(j i))^(d*2)≤ N i) :
    ∀ᶠ i in u,(p^order p (a i))^d ≤ N i := by
  rw [sh,←map_mul,mkA] at v
  obtain ⟨k,t,h⟩ := v
  filter_upwards [w,t (d*2),h] with i b g y
  rw [Pi.mul_apply,padicNorm.mul,power,inv_mul_le_iff₀ (positive _ _),←pow_add] at y
  apply (Nat.pow_le_pow_left (power_bound y) d).trans
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,pow_add,mul_pow,sq (N i)]
  exact Nat.mul_le_mul b g

#print axioms power_bound
#print axioms narrow
end
end SigmaShift
