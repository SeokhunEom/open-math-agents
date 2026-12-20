import SigmaRewindDependent

/-! Dependence holds along the entire two-sided track at each intermediate center. -/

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

def Middle (s : Series u N) (p : ℕ → ℕ) :=
  ∀ᶠ i in u,2*s.M i≤p i ∧ p i≤3*s.M i

lemma Middle.center (h : Middle s p) : Center s p 6 := h.mono fun _ _ => by omega

lemma Middle.move (h : Middle s p) (v : ℤ) : Center s (atZ p v) 4 := by
  filter_upwards [h,s.top.eventually (eventually_ge_atTop v.natAbs)] with i a g
  unfold atZ
  omega

lemma move_word (A : ℕ → ℕ → ℕ) (h : Center s p 6) (v w : ℤ) :
    variableAt u (word A (atZ p v) w)=variableAt u (word A p (v+w)) := by
  apply mk_eq_mk.mpr
  filter_upwards [h.room v] with i a
  simp only [word,atZ]
  congr 2
  omega

lemma Middle.dep (h : Middle s p) (l : Tendsto N u atTop) (v : ℤ) :
    ¬(s.track h.center).free v l := by
  have f := dependent (h.move v) l
  intro g
  apply f
  let t := s.track ((h.move v).up (by decide : 4≤6))
  have e : t.triad 0 = (s.track h.center).triad v := by
    funext i
    fin_cases i
    · simpa only [add_zero] using! move_word s.A h.center v 0
    · simpa only [add_zero] using! move_word s.Q h.center v 0
    simpa only [zero_add] using! move_word s.Q h.center v 1
  change AlgebraicIndependent (constants l) (t.triad 0)
  rw [e]
  exact g

#print axioms Middle.center
#print axioms Middle.move
#print axioms move_word
#print axioms Middle.dep
end
end SigmaRewind
