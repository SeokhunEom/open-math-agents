import SigmaOrderedGreedy

/-! The selected entries span the list algebraically. A derivation that fixes earlier selected entries fixes the entire earlier prefix. -/

namespace SigmaOrdered
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
variable {A I J E : Type} [Field E] [CharZero E]
variable [LinearOrder J] [Fintype J] {x : J → E}

lemma spans {g : I → E} (h : ∀ j,j ∈ keep x → x j ∈ Hull g) (j : J) :
    x j ∈ Hull g := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases a : j ∈ keep x
    · exact h j a
    have b : x j ∈ (adjoin ℚ (past x j)).acl := not_not.mp a
    have c : dSpan ℚ (past x j) ≤ dSpan ℚ (Set.range g) := by
      apply dSpan_le_iff.mpr
      rintro _ ⟨i,l,rfl⟩
      exact ih i l
    exact mem_dSpan.mp (c (mem_dSpan.mpr b))

lemma fixes {δ : Derivation ℚ E E} {t : J}
    (h : ∀ i,i ∈ keep x → i < t → δ (x i) = 0)
    {j : J} (l : j < t) : δ (x j) = 0 := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases a : j ∈ keep x
    · exact h j a l
    have b : x j ∈ (adjoin ℚ (past x j)).acl := not_not.mp a
    apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp b)
    rintro _ ⟨i,m,rfl⟩
    exact ih i m (lt_trans m l)

#print axioms spans
#print axioms fixes
end
end SigmaOrdered
