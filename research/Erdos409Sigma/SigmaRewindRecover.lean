import SigmaRewindCoefficients

/-! Rewinding by an arbitrary short-list distance costs only unrestricted-height table coefficients. -/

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

variable {B : IntermediateField (Tables l) (U u)}

lemma recover (s : Small u N plain p)
    (h : ∀ᶠ i in u,Follows (read c i) (A i) (p i))
    (z : ∀ᶠ i in u,d+1+j≤p i)
    (a : ∀ k : Fin (d+1),variableAt u (fun i => A i (p i+k.val))∈B) :
    variableAt u (fun i => A i (d+1+j))∈B := by
  choose f w using fun x : (Fin (d+1) → ℚ) × ℕ => formula x.1 x.2 j
  let b (k : Fin (d+1)) i := f (read c i,p i) k
  have r : Small u N plain (read c) :=
    SigmaLookup.tuple fun j => mem_lookup.mp (SigmaTables.mem_constants.mp (c j).property).2
  have t (k : Fin (d+1)) : liftQ u (b k)∈Tables l :=
    read_mk.mpr ((r.pair s).map fun z => f z k)
  have e : variableAt u (fun i => A i (d+1+j))=
      ∑ k : Fin (d+1),liftQ u (b k)*variableAt u (fun i => A i (p i+k.val)) := by
    unfold variableAt
    simp only [←map_mul,←map_sum]
    apply mk_eq_mk.mpr
    filter_upwards [h,z] with i y d
    simp only [Finset.sum_apply,Pi.mul_apply]
    exact w (read c i,p i) (A i) y d
  rw [e]
  exact sum_mem fun k _ => mul_mem (B.algebraMap_mem (⟨_,t k⟩ : Tables l)) (a k)

#print axioms recover
end
end SigmaRewind
