import SigmaEchoResidue
import SigmaEchoSignal

/-! Any field with uniformly bounded height at a negligible scale embeds into the base field. -/

namespace SigmaEcho
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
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
open SigmaContact (Flow ShortOrder box powers source output Resonance)
open SigmaLookup (Base)
open SigmaDenominators (regular cost mem_regular cost_le cost_pos nat_mem)
open SigmaSum (size size_mul size_sub)
open SigmaExcess (den_eq split_height)
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w : U u} {c d : ℝ} {p : ∀ᶠ i in u,(y i).Prime}
variable {H F : Subfield (U u)} {K : Subring (U u)} {T : ℕ → ℝ}
variable {D : U u → U u}

lemma below (l : Tendsto M u atTop) (t : Tendsto T u atTop) (e : Tiny u (rate M) T) :
    small t≤ Base l := by
  intro x hx
  obtain ⟨C,h⟩ := mem_bddHeight.mp hx
  apply mem_little.mpr
  apply (Tiny.mul (rate_top l) e (abs_nonneg C)).mono
  filter_upwards [h,t.eventually (eventually_ge_atTop 0)] with i k q
  exact k.trans (mul_le_mul_of_nonneg_right (le_abs_self _) q)

lemma Operates.of_motion (m : Motion H D x a q r y) (a₁ : ∀ x z,D (x+z)=D x+D z)
    (m₁ : ∀ x z,D (x*z)=D x*z+x*D z)
    (g : ∀ z∈H,z∈F → D z∈F) : Operates (H ⊓ F) (localRing H y) D :=
  ⟨a₁,m₁,fun z hz => ⟨m.field z hz.1,g z hz.1 hz.2⟩,
    fun z hz => ⟨m.field z hz.1,m.localize z hz.1 hz.2⟩⟩

#print axioms below
#print axioms Operates.of_motion
end
end SigmaEcho
