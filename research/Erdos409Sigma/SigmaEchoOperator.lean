import SigmaEchoOrder
import SigmaEchoScalars

/-! Restrict a differential operator to the integral test ring and its coefficient field. -/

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

structure Operates (F : Subfield (U u)) (K : Subring (U u)) (D : U u → U u) : Prop where
  add : ∀ x z,D (x+z)=D x+D z
  prod : ∀ x z,D (x*z)=D x*z+x*D z
  scalars : ∀ x∈F,D x∈F
  acts : ∀ x∈K,D x∈K

def Operates.op (h : Operates F K D) : K →+ K where
  toFun x := ⟨D x.val,h.acts _ x.property⟩
  map_zero' := by
    have g := h.add 0 0
    rw [zero_add] at g
    exact Subtype.ext (add_left_cancel (show D 0+ D 0=D 0+0 by rw [←g,add_zero]))
  map_add' _ _ := Subtype.ext (h.add _ _)

lemma Operates.flow [Algebra F K] (h : Operates F K D)
    (i : ∀ t : F,(algebraMap F K t).val=t.val) : Flow F h.op := by
  refine ⟨?_,fun x z => Subtype.ext (h.prod x.val z.val)⟩
  intro t
  refine ⟨⟨D t.val,h.scalars _ t.property⟩,Subtype.ext ?_⟩
  change D (algebraMap F K t).val = _
  rw [i,i]

#print axioms Operates.op
#print axioms Operates.flow
end
end SigmaEcho
