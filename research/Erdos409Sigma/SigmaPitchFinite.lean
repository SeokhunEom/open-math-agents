import SigmaSpinTicket
import SigmaInclineHeight

/-! Integrality at the varying prime controls every lying finite place. -/

namespace SigmaPitch
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
variable {u : Ultrafilter ℕ} {s : ℚ} {V a q r y b : ℕ → ℕ}
variable {x z w : U u} {P : Subfield (U u)} {D : Derivation ℚ (U u) (U u)}

lemma bounded (h : x∈place u y) :
    ∀ᶠ i in u, ∀ v : FinPlace ℚ, 0 < ord v (y i : ℤ) → v.abv (x.rep i) ≤ 1 := by
  change clearAt u y x at h
  unfold clearAt at h
  filter_upwards [h] with i hi v hv
  have hy := unit_nat hv (x.rep i).den_pos hi
  have hz := ord.unit_bound v (x.rep i).num
  conv_lhs => rw [←Rat.num_div_den (x.rep i)]
  rwa [map_div₀,hy,div_one]

lemma inverse (h : x⁻¹∈place u y) (d : x≠0) :
    ∀ᶠ i in u, ∀ v : FinPlace ℚ, 0 < ord v (y i : ℤ) → 1 ≤ v.abv (x.rep i) := by
  have t : ∀ᶠ i in u,(x.rep i)⁻¹=(x⁻¹).rep i := by
    apply mk_eq_iff.mp
    change (liftQ u (x.rep⁻¹))=x⁻¹
    simp only [liftQ,mk_inv,mk_rep]
  filter_upwards [bounded h,t,away d] with i h₀ e n v p
  specialize h₀ v p
  rwa [←e,map_inv₀,inv_le_one₀ (v.abv.pos n)] at h₀

lemma unbounded (p : ∀ᶠ i in u,(y i).Prime) (h : ¬Vanishes u y x) :
    ∀ᶠ i in u, ∀ v : FinPlace ℚ, 0 < ord v (y i : ℤ) → 1 ≤ v.abv (x.rep i) := by
  apply inverse
  · by_cases b : x∈place u y
    · exact ((local_unit p b).mp h).2.2
    exact valuation p b
  rintro rfl
  apply h
  unfold Vanishes
  rw [zero_div];exact zero_mem _

#print axioms bounded
#print axioms inverse
#print axioms unbounded
end
end SigmaPitch
