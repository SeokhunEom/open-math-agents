import SigmaRewindLengths

/-! Rewind from a fixed block strictly preceding a variable failure time. -/

namespace SigmaRewind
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
open SigmaWidePath (Tables suffix)
open SigmaRecurrence (atStep Follows companion block)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure)
open SigmaCorrespondence (Linear)
open SigmaTrack3 (Track)
open SigmaTripleStep (Cap)
open SigmaGenericPair (pair)
variable {d e m n j k : ℕ} {M p b q a r : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v w : ℤ}
variable {x y : U u} {t : Track u N}
variable {s : Series u N}

variable {B : IntermediateField (Tables l) (U u)}

lemma restore (h : Tendsto b u atTop) (k : Small u N plain b)
    (z : ∀ᶠ i in u,∀ m < b i,atStep (read c i) (A i) (p i+m))
    (n : v<0) (t : ∀ r : Fin (d+1),variableAt u (word A (p+b) (v+r.val))∈B) (j : ℕ) :
    variableAt u (word A p (((d+1:ℕ):ℤ)+(j:ℤ)))∈B := by
  let a := fun i => b i-v.natAbs
  let T := fun i => tail (A i) (p i)
  have y : Small u N plain a := k.map fun m => m-v.natAbs
  have m : ∀ᶠ i in u,Follows (read c i) (T i) (a i) := by
    filter_upwards [z] with i g r e
    simpa only [T,tail,atStep,←add_assoc] using g r (e.trans_le (Nat.sub_le _ _))
  have f : ∀ᶠ i in u,d+1+j≤a i := by
    filter_upwards [h.eventually (eventually_ge_atTop (v.natAbs+d+1+j))] with i q
    dsimp [a]
    omega
  have e (r : Fin (d+1)) : variableAt u (fun i => T i (a i+r.val))∈B := by
    convert! t r using 1
    unfold variableAt
    apply mk_eq_mk.mpr
    filter_upwards [h.eventually (eventually_ge_atTop v.natAbs)] with i q
    simp only [T,a,word,atZ,tail,Pi.add_apply]
    congr 2
    omega
  convert! recover y m f e using 1

#print axioms restore
end
end SigmaRewind
