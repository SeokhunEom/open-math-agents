import SigmaHarborMove

/-! Algebraic recovery by transfinite induction uses the label outside the finite exceptional set. -/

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
open SigmaLookup (Short lookup)
open SigmaTri (cl)
variable {L : ℕ → ℕ} {T : Set (U u)} {m : ℕ} {d : I → U u} {h : I → ℝ}

lemma restore {t : Set I} (a : S⊆(E : Set (U u))) (k : E.acl=E)
    (b : ∀ i∈t,f i∈E)
    (y : ∀ i,i∉t → f i∈line (desk S f i) (d i)) (z : ∀ i,i∉t → d i∈E)
    (i : I) : f i∈E := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases w : i∈t
    · exact b i w
    have m : desk S f i≤ E := by
      apply adjoin_le_iff.mpr
      apply Set.union_subset a
      rintro _ ⟨j,h,rfl⟩
      exact ih j h
    exact ((acl_mono (adjoinSet_le_iff.mpr
      ⟨m,Set.singleton_subset_iff.mpr (z i w)⟩)).trans k.le) (y i w)

def Compact (l : Tendsto M u atTop) (S : Set (U u)) (E : IntermediateField ℚ (U u)) :=
  ∀ m : ℕ,∃ (T : Set (U u)) (L : ℕ → ℕ),T.Finite ∧ T⊆(E : Set (U u)) ∧
    Short (m+1) u M L ∧ E≤ cl (S ∪ T ∪ (lookup l L : Set (U u)))

#print axioms restore
#print axioms Compact
end
end SigmaHarbor
