import SigmaReachNear
import SigmaReachForward

/-! The initial closure contains a finite-dimensional integer span with all early positions it captures. -/

namespace SigmaReach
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
open SigmaPackBox (Low Fit width controlled)
variable {B K : ℕ → ℕ} {I J : Type} {Z : I → U u}


open SigmaProbes
open SigmaCorrespondence (Step)
open SigmaRewind (Series Middle Center)
open SigmaForecast (point state Duo Vec readAt Law InBox Tested Source Rigid Program)
open SigmaSharp (belongs)
variable {s : Series u N} {G H : ℕ → ℕ}

def rows (s : Series u N) (p : ℕ → ℕ) (l : Tendsto N u atTop) : Set (U u) :=
  {x | x=1 ∨ ∃ b,Early u N b ∧ Held s p l b ∧ (x=(row s p b).1 ∨ x=(row s p b).2)}

def space (s : Series u N) (p : ℕ → ℕ) (l : Tendsto N u atTop) :=
  Submodule.span (constants l) (rows s p l)

lemma captured (i : x∈rows s p l) : x∈ground s p l := by
  rcases i with rfl|⟨_,_,a,rfl|rfl⟩
  · exact one_mem _
  · exact a.1
  exact a.2

lemma whole (st : Stage s p) (L : Tendsto N u atTop) (i : x∈rows s p L) :
    ∃ f : ℕ → ℕ,(∀ᶠ i in u,f i≤N i^5) ∧ variableAt u f=x := by
  rcases i with rfl|⟨b,e,_,rfl|rfl⟩
  · refine ⟨fun _ => 1,(L.eventually (eventually_ge_atTop 1)).mono fun _ b => one_le_pow₀ b,?_⟩
    unfold variableAt
    simp only [Nat.cast_one]
    exact map_one (liftQ u)
  · exact ⟨_,(st.caps e).1,rfl⟩
  exact ⟨_,(st.caps e).2,rfl⟩

lemma Stage.finite (st : Stage s p) (L : Tendsto N u atTop) :
    FiniteDimensional (constants L) (space s p L) :=
  SigmaBank.finite L (SigmaDouble.nat_small L (st.caps Early.zero).1)
    (SigmaDouble.nat_small L (st.caps Early.zero).2) (fun _ => captured) (fun _ => whole st L)

lemma contain (i : x∈space s p l) : x∈ground s p l := by
  have m : space s p l ≤ (ground s p l).toSubalgebra.toSubmodule :=
    Submodule.span_le.mpr fun _ => captured
  exact m i

#print axioms captured
#print axioms whole
#print axioms Stage.finite
#print axioms contain
end
end SigmaReach
