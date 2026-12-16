import SigmaSharpFinite

/-! The ring of sequences integral at the varying second square prime. -/

namespace SigmaPlace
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}

def clearAt (u : Ultrafilter ℕ) (r : ℕ → ℕ) (x : U u) :=
  ∀ᶠ i in u,(r i).Coprime (x.rep i).den

lemma clear_mk (r : ℕ → ℕ) (f : ℕ → ℚ) :
    clearAt u r (liftQ u f) ↔ ∀ᶠ i in u,(r i).Coprime (f i).den := by
  unfold clearAt
  apply eventually_congr
  filter_upwards [eventually_rep_mk u f] with i hi
  rw [show (liftQ u f).rep i=f i from hi]

def place (u : Ultrafilter ℕ) (r : ℕ → ℕ) : Subring (U u) where
  carrier := {x | clearAt u r x}
  one_mem' := by
    change clearAt u r 1
    rw [←map_one (liftQ u),clear_mk]
    simp
  zero_mem' := by
    change clearAt u r 0
    rw [←map_zero (liftQ u),clear_mk]
    simp
  neg_mem' := by
    intro x a
    change clearAt u r (-x)
    rw [←mk_rep x,←map_neg]
    apply (clear_mk _ _).mpr
    simpa [clearAt] using (show clearAt u r x from a)
  mul_mem' := by
    intro x y a b
    change clearAt u r (x*y)
    rw [←mk_rep x,←mk_rep y,←map_mul]
    apply (clear_mk _ _).mpr
    filter_upwards [show clearAt u r x from a,show clearAt u r y from b] with i h k
    exact (h.mul_right k).of_dvd_right (Rat.mul_den_dvd ..)
  add_mem' := by
    intro x y a b
    change clearAt u r (x+y)
    rw [←mk_rep x,←mk_rep y,←map_add]
    apply (clear_mk _ _).mpr
    filter_upwards [show clearAt u r x from a,show clearAt u r y from b] with i h k
    exact (h.mul_right k).of_dvd_right (Rat.add_den_dvd ..)

lemma mem_place : x∈place u r ↔ ∀ᶠ i in u,(r i).Coprime (x.rep i).den := Iff.rfl

lemma nat_place (u : Ultrafilter ℕ) (r q : ℕ → ℕ) :
    variableAt u q∈place u r := (clear_mk _ _).mpr (by simp)

#print axioms mem_place
#print axioms nat_place
end
end SigmaPlace
