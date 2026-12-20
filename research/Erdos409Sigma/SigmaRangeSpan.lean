import SigmaRangeGlobal

/-! The span of all reachable coordinates at subpower offsets has finite rank. -/

namespace SigmaRange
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
variable {c : Fin (d+1) → constants l}
variable {x y : U u} {t : Track u N}
open SigmaPackBox (Low Fit width controlled)
variable {B K : ℕ → ℕ} {I J : Type} {Z : I → U u}


open SigmaProbes
open SigmaCorrespondence (Step)
open SigmaRewind (Series Middle Center)
open SigmaForecast (point state Duo Vec readAt Law InBox Tested Source Rigid Program)
open SigmaSharp (belongs)
variable {s : Series u N} {G H : ℕ → ℕ}
open SigmaReach (Slow Stage Early roundUp dyadic listed_round bucket)
variable {R P : ℕ → ℕ} {X Y : Type}
open SigmaReach (afterAt observe row startAt nextAt bounds)
open SigmaRemove (Enough)

abbrev ground (A Q : ℕ → ℕ → ℕ) (l : Tendsto N u atTop) :=
  planeAt A Q 0 l

def Held (A Q : ℕ → ℕ → ℕ) (l : Tendsto N u atTop) (b : ℕ → ℕ) :=
  (point u A Q b).1∈ground A Q l ∧ (point u A Q b).2∈ground A Q l

lemma initial (A Q : ℕ → ℕ → ℕ) (l : Tendsto N u atTop) : Held A Q l 0 :=
  ⟨SigmaSharp.source_mem l _ _ true,SigmaSharp.source_mem l _ _ false⟩

lemma Held.subset (a : Held A Q l b) : planeAt A Q b l≤ground A Q l := by
  unfold ground planeAt belongs
  conv_rhs => rw [←acl_acl]
  apply acl_mono
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨i,rfl⟩
  cases i
  · exact a.2
  exact a.1

lemma Held.succ (a : Held A Q l b) (st : Album u N A Q) (eb : Dash u N b) :
    Held A Q l (b+1) := by
  have e : planeAt A Q (b+1) l=planeAt A Q b l := by
    exact st.exchange eb l
  have h := e.le.trans a.subset
  exact ⟨h (SigmaSharp.source_mem l _ _ true),h (SigmaSharp.source_mem l _ _ false)⟩

def rows (A Q : ℕ → ℕ → ℕ) (l : Tendsto N u atTop) : Set (U u) :=
  {x | x=1 ∨ ∃ b,Dash u N b ∧ Held A Q l b ∧ (x=(point u A Q b).1 ∨ x=(point u A Q b).2)}

def space (A Q : ℕ → ℕ → ℕ) (l : Tendsto N u atTop) :=
  Submodule.span (constants l) (rows A Q l)

lemma captured (i : x∈rows A Q l) : x∈ground A Q l := by
  rcases i with rfl|⟨_,_,a,rfl|rfl⟩
  · exact one_mem _
  · exact a.1
  exact a.2

lemma whole (st : Album u N A Q) (L : Tendsto N u atTop) (i : x∈rows A Q L) :
    ∃ f : ℕ → ℕ,(∀ᶠ i in u,f i≤N i^5) ∧ variableAt u f=x := by
  rcases i with rfl|⟨b,e,_,rfl|rfl⟩
  · refine ⟨fun _ => 1,(L.eventually (eventually_ge_atTop 1)).mono fun _ b => one_le_pow₀ b,?_⟩
    unfold variableAt
    simp only [Nat.cast_one]
    exact map_one (liftQ u)
  · exact ⟨_,(st.caps e).1,rfl⟩
  exact ⟨_,(st.caps e).2,rfl⟩

lemma Album.finite (st : Album u N A Q) (L : Tendsto N u atTop) :
    FiniteDimensional (constants L) (space A Q L) :=
  SigmaBank.finite L (SigmaDouble.nat_small L (st.caps (const st.top 0)).1)
    (SigmaDouble.nat_small L (st.caps (const st.top 0)).2) (fun _ => captured) (fun _ => whole st L)

lemma contain (i : x∈space A Q l) : x∈ground A Q l := by
  have m : space A Q l ≤ (ground A Q l).toSubalgebra.toSubmodule :=
    Submodule.span_le.mpr fun _ => captured
  exact m i

#print axioms initial
#print axioms Held.subset
#print axioms Held.succ
#print axioms captured
#print axioms whole
#print axioms Album.finite
#print axioms contain
end
end SigmaRange
