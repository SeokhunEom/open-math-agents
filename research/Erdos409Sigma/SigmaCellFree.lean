import SigmaCellDirections

/-! If two coordinates of a rich pair are dependent, any moving one is itself rich. -/

namespace SigmaCell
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaGenericPair (pair column atPoint evaluate)
variable {I J K H : Type} {B : ℕ → ℕ} {c : ℕ → J} {f : ℕ → I} {t : ℕ → K}
variable {a q r p x y : ℕ → ℕ} {d n m k : ℕ}

def trim (t : ℕ → K) (E : Tangent l (plus c t)) : Tangent l c where
  toFun := E
  map_add' := map_add E
  map_smul' := by
    intro a x
    have e : E a.val=0 :=
      E.map_algebraMap ⟨a.val,extend l c t a.property⟩
    change E (a.val*x)=a.val*E x
    rw [Derivation.leibniz,e,smul_zero,add_zero,smul_eq_mul]
  map_one_eq_zero' := E.map_one_eq_zero
  leibniz' := E.leibniz

lemma free (g : ¬AlgebraicIndependent (localField l c) (pair u x y))
    {D : Tangent l c} (m : D (variableAt u x)=1)
    (b : Rich u N B c (plus x y)) : Rich u N B c x := by
  intro K t a s
  have h : Small u N (plus c t) y := by
    by_contra v
    obtain ⟨E,n⟩ := movable l v
    have e : (trim t E) (variableAt u x)=0 :=
      E.map_algebraMap ⟨variableAt u x,(read_nat l).mpr s⟩
    exact one_ne_zero (n.symm.trans (frozen g m (trim t E) e))
  exact b t a (s.pair h)

lemma Rich.swap (b : Rich u N B c (plus x y)) : Rich u N B c (plus y x) :=
  fun t a s => b t a (s.map Prod.swap)

#print axioms trim
#print axioms free
#print axioms Rich.swap
end
end SigmaCell
