import SigmaCoarseSize
import SigmaCoarseSubfield

/-! The residue field retains characteristic zero at a fixed rational prime. -/

namespace SigmaCoarse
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}

lemma fixed (l : Tendsto N u atTop) (p : ℕ) [Fact p.Prime] (c : ℚ) :
    liftQ u (fun _ => c) ∈ A p l := by
  rw [mkA]
  exact ⟨fun _ => order p c,SigmaRange.const l _,Eventually.of_forall fun _ => upper p c⟩

def embed (p : ℕ) [Fact p.Prime] (l : Tendsto N u atTop) : ℚ →+* A p l where
  toFun c := ⟨_,fixed l p c⟩
  map_zero' := Subtype.ext (map_zero (liftQ u))
  map_one' := Subtype.ext (map_one (liftQ u))
  map_add' a b := Subtype.ext (map_add (liftQ u) (fun _ => a) (fun _ => b))
  map_mul' a b := Subtype.ext (map_mul (liftQ u) (fun _ => a) (fun _ => b))

instance characteristic (p : ℕ) [Fact p.Prime] (l : Tendsto N u atTop) : CharZero (L p l) where
  cast_injective := by
    intro m n h
    let f := (res p l).comp (embed p l)
    have e : f m=f n := by rw [map_natCast,map_natCast]; exact h
    exact Nat.cast_injective (R:=ℚ) (f.injective e)

#print axioms fixed
#print axioms characteristic
end
end SigmaCoarse
