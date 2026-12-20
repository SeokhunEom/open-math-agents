import SigmaMarks2Contain

/-! After the dimension threshold a single later sample determines every earlier stabilized vector, even for singular operators. -/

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

open LinearMap
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

lemma generalized_inverse (f : Module.End ℚ V) : ∃ g : Module.End ℚ V,∀ x,f (g (f x))=f x := by
  obtain ⟨s,h⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g,w⟩ := s.exists_extend
  refine ⟨g,fun x => ?_⟩
  have b : g (f x) = s (f.rangeRestrict x) := LinearMap.congr_fun w (f.rangeRestrict x)
  rw [b]
  exact congrArg Subtype.val (LinearMap.congr_fun h (f.rangeRestrict x))

lemma rewind (f : Module.End ℚ V) (n : ℕ) :
    ∃ g : Module.End ℚ V,∀ x,g ((f^n) x)=(f^(finrank ℚ V)) x := by
  obtain ⟨s,h⟩ := generalized_inverse (f^n)
  refine ⟨(f^(finrank ℚ V)).comp s,fun x => ?_⟩
  have v : s ((f^n) x)-x∈ker (f^n) := by rw [LinearMap.mem_ker,map_sub,h,sub_self]
  exact sub_eq_zero.mp (by
    rw [comp_apply,←map_sub]
    exact LinearMap.mem_ker.mp (Module.End.ker_pow_le_ker_pow_finrank f n v))

#print axioms generalized_inverse
#print axioms rewind
end
end SigmaRewind
