import SigmaHarborMove

/-! At the immediate next index the preceding field has acquired precisely one generator. -/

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
lemma next_desk {i j : I} (e : i< j) (k : ∀ t,i< t → ¬t< j) :
    desk S f j=(desk S f i).adjoinSet {f i} := by
  have r : f '' Set.Iio j=f '' Set.Iio i ∪ {f i} := by
    ext a
    constructor
    · rintro ⟨t,v,rfl⟩
      rcases lt_trichotomy t i with h|rfl|h
      · exact .inl ⟨t,h,rfl⟩
      · exact .inr rfl
      exact (k t h v).elim
    rintro (⟨u,w,rfl⟩|rfl)
    · exact ⟨u,lt_trans w e,rfl⟩
    exact ⟨i,e,rfl⟩
  rw [desk,desk,r,adjoinSet_eq,←adjoin_union,Set.union_assoc]

lemma successor {i : I} (e : ∃ j,i< j) :
    ∃ j,i< j ∧ ∀ t,i< t → ¬t< j := by
  exact wellFounded_lt.has_min (Set.Ioi i) e

#print axioms next_desk
#print axioms successor
end
end SigmaHarbor
