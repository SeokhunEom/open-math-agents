import SigmaHarborMove

/-! Restriction to a strict initial segment preserves each field exactly. -/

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

omit [WellFoundedLT I] in
lemma before (S : Set (U u)) (f : I → U u) (j : I) (i : Set.Iio j) :
    desk S (fun a : Set.Iio j => f a.val) i=desk S f i.val := by
  have r : (fun a : Set.Iio j => f a.val) '' Set.Iio i=f '' Set.Iio i.val := by
    ext a
    constructor
    · rintro ⟨t,v,rfl⟩
      exact ⟨t.val,v,rfl⟩
    rintro ⟨t,v,rfl⟩
    exact ⟨⟨t,lt_trans v i.property⟩,v,rfl⟩
  rw [desk,desk,r]

omit [WellFoundedLT I] in
lemma end_field (S : Set (U u)) (f : I → U u) (j : I) :
    adjoin ℚ (S ∪ Set.range (fun a : Set.Iio j => f a.val))=desk S f j := by
  have r : Set.range (fun a : Set.Iio j => f a.val)=f '' Set.Iio j := by
    ext a
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t.val,t.property,rfl⟩
    rintro ⟨t,v,rfl⟩
    exact ⟨⟨t,v⟩,rfl⟩
  rw [r,desk]

#print axioms before
#print axioms end_field
end
end SigmaHarbor
