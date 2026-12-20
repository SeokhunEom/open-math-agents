import SigmaRewindLog

/-! A full track admits a common recurrence on the forward half, and the first failure is deep. -/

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

lemma initial (h : Center s p 6) (g : (s.track h).Full l) :
    ∃ d,∃ c : Fin (d+1) → constants l,∀ k : ℕ,∀ᶠ i in u,ok s c i (p i+k) := by
  obtain ⟨d,c,b⟩ := g.forward
  refine ⟨d,c,fun k => ?_⟩
  simpa only [atZ,←Nat.cast_add,Int.toNat_natCast] using
    (criterion (c:=c) h k).mp (b k)

def Break (s : Series u N) (p b : ℕ → ℕ) (c : Fin (d+1) → constants l) :=
  Tendsto b u atTop ∧ ∀ᶠ i in u,b i < s.M i ∧ ¬ok s c i (p i+b i) ∧
    ∀ m < b i,ok s c i (p i+m)

lemma Break.center (h : Center s p 5) (z : Break s p b c) :
    Center s (p+b) 6 := by
  filter_upwards [h,z.2] with i a u
  simp only [Pi.add_apply]
  omega

lemma Break.before (z : Break s p b c) (a : v<0) :
    ∀ᶠ i in u,ok s c i (atZ (p+b) v i) := by
  filter_upwards [z.2,z.1.eventually (eventually_ge_atTop v.natAbs)] with i g y
  rw [show atZ (p+b) v i=p i+(b i-v.natAbs) by simp only [atZ,Pi.add_apply];omega]
  exact g.2.2 _ (by omega)

lemma Break.fails (z : Break s p b c) (h : Center s (p+b) 6) : ¬(s.track h).Full l := by
  intro g
  have e : Both c (s.track h) 0 :=
    g.extend (c:=c) fun i a => (criterion h i).mpr (z.before a)
  obtain ⟨i,m,w⟩ := (z.2.and ((criterion h 0).mp e)).exists
  apply m.2.1
  simpa only [atZ,add_zero,Int.toNat_natCast,Pi.add_apply] using w

#print axioms initial
#print axioms Break.center
#print axioms Break.before
#print axioms Break.fails
end
end SigmaRewind
