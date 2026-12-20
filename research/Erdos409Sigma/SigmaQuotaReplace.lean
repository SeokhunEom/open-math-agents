import SigmaQuotaApply
import SigmaQuotaEstimate

/-! Replace all prime coordinates with generators whose aggregate height is controlled by the parameter costs. -/

namespace SigmaQuota
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta hiding ratio
open scoped Classical
open ArithmeticJacobian
open SigmaUltralog hiding source
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (source output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)
open SigmaPitch (enlarge Pays)
open SigmaEcho (Response Low Control Data Motion)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaTri (cl prior)
open SigmaVolumeModel (Hull Coordinates)
open Finset
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {I A : Type} [LinearOrder I]
variable {z : A → U u} {x c : I → U u} {f : I → Slot → U u}
variable {D : A ⊕ I → Derivation ℚ (U u) (U u)}
variable {Q R B Y P : I → ℕ → ℕ} {ε δ C : ℝ}

variable [Fintype I] [Fintype A]

theorem Layers.replace (l : Tendsto M u atTop) (t : Uniform u M C) (p : 2≤ C)
    (h : Layers M z B Q R Y P) (b : ∀ i,z i∈small (rate_top l))
    (e : 0<ε) :
    ∃ c : I → U u,(∀ i,Replaces (earlier z (primes u Q) i) (Q i) (R i) (c i)) ∧
      ∀ᶠ j in u,(∑ i,height ((c i).rep j)) ≤ C*((∑ i,SigmaUltralog.cost ((z i).rep j))+
        charge ℚ ℚ + ε*rate M j) := by
  let δ : ℝ := ε/(1+Fintype.card I)
  have d : 0<δ := by unfold δ;positivity
  have w : δ+Fintype.card I*δ=ε := by
    rw [←one_mul δ,←mul_assoc,mul_one,←add_mul]
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨D,ax⟩ := SigmaVolumeModel.coordinates h.free
  choose c v f m n g a using fun i => invoice (h.row ax i) (base ax i)
    (h.scope i) l t (h.newR i) (h.newA i) p d
  refine ⟨c,v,?_⟩
  simpa only [w] using estimate l (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) p) d ax
    (h.bounded l b) m n g a

#print axioms Layers.replace
end
end SigmaQuota
