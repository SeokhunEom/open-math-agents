import SigmaRewindStack

/-! Offsets evaluated in a shifted series are the images of the corresponding nonnegative translates. -/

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

def pos (v : ℤ) (j : ℕ) : ℤ := ((j:ℤ)+v).toNat

lemma slide (A : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (v w : ℤ) :
    variableAt o (word (gather fun _ => A) (shift p) (v+w)) =
      P.hom (fun j => variableAt u (word A p (pos v j+w))) := by
  rw [P.nat]
  apply mk_eq_mk.mpr
  apply P
  filter_upwards [eventually_ge_atTop v.natAbs] with j g
  refine .of_forall fun i => ?_
  simp only [word,atZ,shift,gather_pair,pos]
  congr 2
  omega

lemma triad (h : Center s p 4) (v : ℤ) :
    ((s.stack P).track ((h.stack P).up (by decide : 5≤6))).triad v =
      fun i => P.hom (fun j => (s.track (h.up (by decide : 4≤6))).triad (pos v j) i) := by
  funext i
  fin_cases i
  · simpa only [add_zero] using! slide P s.A p v 0
  · simpa only [add_zero] using! slide P s.Q p v 0
  exact slide P s.Q p v 1

#print axioms slide
#print axioms triad
end
end SigmaRewind
