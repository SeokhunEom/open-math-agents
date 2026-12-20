import SigmaReachSlow

/-! Place the center in the middle range with room for every subpower translate. -/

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

def Huge (s : Series u N) := ∀ G,Slow G → ∀ᶠ i in u,G (N i) ≤ s.M i

structure Stage (s : Series u N) (p : ℕ → ℕ) : Prop where
  huge : Huge s
  middle : ∀ᶠ i in u,2*s.M i≤p i ∧ 2*p i≤5*s.M i

def Early (u : Ultrafilter ℕ) (N b : ℕ → ℕ) :=
  ∃ G,Slow G ∧ ∀ᶠ i in u,b i≤G (N i)

lemma Early.zero : Early u N 0 := ⟨_,const 0,.of_forall fun _ => le_rfl⟩

lemma Early.add (x : Early u N a) (y : Early u N b) : Early u N (a+b) := by
  obtain ⟨G,g,t⟩ := x
  obtain ⟨H,h,w⟩ := y
  exact ⟨_,g.add h,(t.and w).mono fun _ h => Nat.add_le_add h.1 h.2⟩

lemma Early.succ (x : Early u N b) : Early u N (b+1) :=
  x.add ⟨_,const 1,.of_forall fun _ => le_rfl⟩

lemma Early.small (x : Early u N b) : Small u N plain b := by
  obtain ⟨G,g,t⟩ := x
  intro k
  refine ⟨fun n _ => range (G n+1),?_,t.mono fun _ h => mem_range.mpr (Nat.lt_succ_of_le h)⟩
  filter_upwards [(g.add (const 1)) k] with n e _
  rwa [card_range]

lemma Stage.room (z : Stage s p) (x : Early u N b) : ∀ᶠ i in u,2*b i ≤ s.M i := by
  obtain ⟨G,g,t⟩ := x
  exact (t.and (z.huge _ ((const 2).mul g))).mono fun _ h =>
    (Nat.mul_le_mul_left 2 h.1).trans h.2

lemma Stage.center (z : Stage s p) (x : Early u N b) : Middle s (p+b) := by
  filter_upwards [z.room x,z.middle] with i a h
  simp only [Pi.add_apply]
  omega

lemma Stage.plane (z : Stage s p) (l : Tendsto N u atTop) (x : Early u N b) :
    (s.track (z.center x).center).Plane l :=
  SigmaRemove.plane l (z.huge _ SigmaRemove.span_bound) (z.center x)

#print axioms Early.zero
#print axioms Early.add
#print axioms Early.succ
#print axioms Early.small
#print axioms Stage.room
#print axioms Stage.center
#print axioms Stage.plane
end
end SigmaReach
