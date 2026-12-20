import SigmaQuotaRoom

/-! Translate the iteration and the balanced prime conditions from natural numbers to the ultrafield. -/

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
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}

structure Cell (M a q r y b : ℕ) : Prop where
  pa : a.Prime
  pq : q.Prime
  pr : r.Prime
  py : y.Prime
  dis : a≠q ∧ a≠r ∧ q≠r
  high : M≤ y
  bn : 0< b
  box : M≤ a ∧ M≤ q ∧ M≤ r ∧
    a^degree≤ M^(degree+1) ∧ q^degree≤ M^(degree+1) ∧ r^degree≤ M^(degree+1)
  step : (a+1)*(q^2+q+1)*(r^2+r+1)=b*y^2+1

def Cells (u : Ultrafilter ℕ) (M a q r y b : ℕ → ℕ) :=
  ∀ᶠ i in u,Cell (M i) (a i) (q i) (r i) (y i) (b i)

lemma Cells.check (h : Cells u M a q r y b) (l : Tendsto M u atTop) :
    Window u M a q r y b := by
  have t : Close u M a q r := h.mono fun _ e => e.box
  apply t.window l (h.mono fun _ e => e.pa) (h.mono fun _ e => e.pq)
    (h.mono fun _ e => e.pr) (h.mono fun _ e => e.dis) (h.mono fun _ e => e.py)
    (h.mono fun _ e => e.high) (h.mono fun _ e => e.bn)
  unfold output G N
  rw [sub_eq_iff_eq_add]
  simp only [←map_one (liftQ u),←map_mul,←map_add,←map_pow]
  apply mk_eq_mk.mpr
  filter_upwards [h] with i k
  simp only [Pi.mul_apply,Pi.add_apply,Pi.pow_apply,Pi.one_apply]
  exact_mod_cast k.step

#print axioms Cell
#print axioms Cells
#print axioms Cells.check
end
end SigmaQuota
