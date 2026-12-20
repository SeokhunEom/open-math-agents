import SigmaQuotaFamily

/-! One multiplier independent of the number of layers controls the total height of a replacement basis. -/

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

def Limit (l : Tendsto M u atTop) (C : ℝ) :=
  ∀ {I A : Type} [LinearOrder I] [Fintype I] [Fintype A]
    {z : A → U u} {B Q R Y P : I → ℕ → ℕ},
    Family M z B Q R Y P → (∀ i,z i∈small (rate_top l)) →
    ∀ ε : ℝ,0<ε → ∃ c : I → U u,
      Equivalent z (primes u Q) c ∧
      (∀ i,Replaces (earlier z (primes u Q) i) (Q i) (R i) (c i)) ∧
      ∀ᶠ j in u,(∑ i,height ((c i).rep j)) ≤ C*((∑ i,SigmaUltralog.cost ((z i).rep j))+
        ε*rate M j)

theorem total (l : Tendsto M u atTop) : ∃ C : ℝ,2≤ C ∧ Limit l C := by
  obtain ⟨C,p,u₀⟩ := ample l
  refine ⟨C,p,?_⟩
  intro I A _ _ _ z B Q R Y P g h ε e
  have q : 0<ε/2 := by positivity
  obtain ⟨c,m,v⟩ := (g.layers l).replace l u₀ p h q
  refine ⟨c,(g.layers l).equivalent m,m,?_⟩
  filter_upwards [v,Tiny.const (rate_top l) (charge ℚ ℚ) _ q] with j t a
  exact t.trans (mul_le_mul_of_nonneg_left (by linarith only [a]) (by linarith only [p]))

#print axioms Limit
#print axioms total
end
end SigmaQuota
