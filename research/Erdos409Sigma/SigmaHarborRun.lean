import SigmaHarborPath

/-! Choose an admissible extension whenever possible, by well-founded recursion. -/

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

abbrev FieldAt (u : Ultrafilter ℕ) := IntermediateField ℚ (U u)

lemma selector (l : Tendsto M u atTop) (C : ℝ) :
    ∃ g : FieldAt u → U u × ℝ,∀ E,Done l C E ∨ Move l C E (g E).1 (g E).2 := by
  have e (E : FieldAt u) : ∃ t : U u × ℝ,Done l C E ∨ Move l C E t.1 t.2 := by
    by_cases h : ∃ z p,Move l C E z p
    · obtain ⟨z,p,f⟩ := h
      exact ⟨(z,p),Or.inr f⟩
    exact ⟨(0,0),.inl h⟩
  exact Classical.axiomOfChoice e

lemma run (I : Type) [LinearOrder I] [WellFoundedLT I] (l : Tendsto M u atTop)
    (C : ℝ) (S : Set (U u)) :
    ∃ (f : I → U u) (p : I → ℝ),∀ i,Done l C (desk S f i) ∨ Move l C (desk S f i) (f i) (p i) := by
  obtain ⟨g,b⟩ := selector l C
  let next (i : I) (t : (j : I) → j< i → U u × ℝ) :=
    g (adjoin ℚ (S ∪ Set.range (fun j : Set.Iio i => (t j.val j.property).1)))
  let a := wellFounded_lt.fix (C:=fun _ => U u × ℝ) next
  let f := fun i => (a i).1
  have eq (i : I) : a i=g (desk S f i) := by
    have w : Set.range (fun j : Set.Iio i => (a j.val).1) = f '' Set.Iio i := by
      ext x
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨j.val,j.property,rfl⟩
      rintro ⟨j,e,rfl⟩
      exact ⟨⟨j,e⟩,rfl⟩
    have e : a i=next i (fun j _ => a j) := wellFounded_lt.fix_eq next i
    rw [e]
    dsimp only [next,desk]
    rw [w]
  refine ⟨f,fun i => (a i).2,fun i => ?_⟩
  change Done l C (desk S f i) ∨ Move l C (desk S f i) (a i).1 (a i).2
  rw [eq]
  exact b _

#print axioms selector
#print axioms run
end
end SigmaHarbor
