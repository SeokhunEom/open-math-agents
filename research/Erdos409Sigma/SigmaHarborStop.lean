import SigmaHarborZero
import SigmaHarborRun
import SigmaHarborCut

/-! An uncountable well order must encounter a terminal position. -/

namespace SigmaHarbor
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
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaQuota (Uniform Row NewAxis)
open SigmaSequence (Fuel desk stage)
variable {I : Type} [LinearOrder I] [WellFoundedLT I]
variable {f : I → U u} {p : I → ℝ}
variable {C B : ℝ} {S : Set (U u)}

def Stop (l : Tendsto M u atTop) (C : ℝ) (S : Set (U u)) :=
  ∃ (J : Type) (_ : LinearOrder J) (_ : WellFoundedLT J)
    (f : J → U u) (p : J → ℝ), Path l C S f p ∧ Done l C (adjoin ℚ (S ∪ Set.range f))

lemma stop_aux (I : Type) [LinearOrder I] [WellFoundedLT I] [Uncountable I]
    (g : Fuel l S B) (C : ℝ) : Stop l C S := by
  obtain ⟨f,p,v⟩ := run I l C S
  have e : {i | Done l C (desk S f i)}.Nonempty := by
    by_contra h
    have t : Path l C S f p := fun i => (v i).resolve_left fun m => h ⟨i,m⟩
    exact not_countable (t.countable g)
  obtain ⟨i,m,b⟩ := wellFounded_lt.has_min _ e
  refine ⟨Set.Iio i,inferInstance,inferInstance,fun j => f j.val,fun j => p j.val,?_,?_⟩
  · intro j
    rw [before]
    exact (v j.val).resolve_left (fun k => b _ k j.property)
  rw [end_field]
  exact m

lemma stop (g : Fuel l S B) (C : ℝ) : Stop l C S := by
  obtain ⟨I,h⟩ : ∃ I : Type,Uncountable I := ⟨ℝ,inferInstance⟩
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let : WellFoundedLT I := IsWellOrder.wf (r:=(WellOrderingRel : I → I → Prop))
  exact stop_aux I g C

#print axioms Stop
#print axioms stop_aux
#print axioms stop
end
end SigmaHarbor
