import SigmaRewindImpossible
import SigmaRewindShifts

/-! No interior center in a superlogarithmic broad quartic family has three independent coordinates. -/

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
open SigmaStack (Stack gather gather_pair)
variable {o : Ultrafilter ℕ} (P : Stack u o)

lemma onward (g : t.free 0 l) :
    ∃ k,∀ v : ℤ,0≤v → Generic l k (t.triad v) := by
  obtain ⟨k,h⟩ := SigmaShortRank.generic l (t.triad 0)
  refine ⟨k,fun v a => ?_⟩
  obtain ⟨f,b⟩ := later g a
  exact h _ (fun j => b (le_acl _ (subset_adjoin _ _ ⟨j,rfl⟩)))
    (SigmaTripleStep.full f (t.step v) (t.step (v+1)) (Or.inl rfl))

lemma full_shift (h : Center s p 4) (g : (s.track (h.up (by decide : 4≤6))).free 0 l) :
    ((s.stack P).track ((h.stack P).up (by decide : 5≤6))).Full (P.top l) := by
  obtain ⟨k,f⟩ := onward g
  intro v
  let L := P.top l
  let t := (s.stack P).track ((h.stack P).up (by decide : 5≤6))
  have a : AlgebraicIndependent (Tables L) (t.triad v) := by
    unfold t
    rw [triad P h v]
    exact P.generic (k:=k) (z:=fun j => (s.track (h.up (by decide : 4≤6))).triad (pos v j))
      l (fun j => f _ (by simp [pos]))
  have i : AlgebraicIndependent (SigmaTables.localField L plain) (t.triad v) := a
  exact i.restrictScalars (algebraMap (constants L) (SigmaTables.localField L plain)).injective

theorem dependent (h : Center s p 4) (l : Tendsto N u atTop) :
    ¬(s.track (h.up (by decide : 4≤6))).free 0 l := by
  intro g
  obtain ⟨o,P⟩ := SigmaStack.exists_stack u
  exact no_full (h.stack P) (P.top l) (full_shift P h g)

#print axioms onward
#print axioms full_shift
#print axioms dependent
end
end SigmaRewind
