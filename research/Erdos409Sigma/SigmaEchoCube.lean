import SigmaEchoProducts

/-! A fixed band on the three integers keeps each test monomial short. -/

namespace SigmaEcho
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
open SigmaContact (Flow ShortOrder box powers source output Resonance)
open SigmaLookup (Base)
open SigmaDenominators (regular cost mem_regular cost_le cost_pos nat_mem)
open SigmaSum (size size_mul size_sub)
open SigmaExcess (den_eq split_height)
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w : U u} {c d : ℝ} {p : ∀ᶠ i in u,(y i).Prime}
variable {H F : Subfield (U u)} {K : Subring (U u)} {T : ℕ → ℝ}
variable {D : U u → U u}

def band (u : Ultrafilter ℕ) (M a : ℕ → ℕ) :=
  ∀ᶠ i in u,rate a i≤(1001/1000)*rate M i

lemma band.short (l : Tendsto M u atTop) (h : band u M a) :
    Short l (1001/1000) (N u a) := by
  refine short_mk.mpr ⟨nat_mem l a,?_⟩
  apply (Tiny.const (rate_top l) 0).mono
  filter_upwards [h] with i e
  rw [sub_le_iff_le_add,zero_add,size,Rat.cast_natCast]
  exact max_le (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) e

lemma cube (l : Tendsto M u atTop) (ha : band u M a) (hq : band u M q) (hr : band u M r)
    (t : SigmaContact.Cube 72) :
    Short l (216*(1001/1000)) (powers (N u a) (N u q) (N u r) 72 t) := by
  apply Short.mono ((((ha.short l).pow t.1.val).mul ((hq.short l).pow t.2.1.val)).mul
    ((hr.short l).pow t.2.2.val))
  rw [←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  exact_mod_cast (show t.1.val+t.2.1.val+t.2.2.val≤216 by omega)

#print axioms band
#print axioms band.short
#print axioms cube
end
end SigmaEcho
