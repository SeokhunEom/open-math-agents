import SigmaRangeCountable
import SigmaRangeLevels

/-! A window may be taken at a nearby listed level while using the same forward arrays. -/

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
open SigmaReach (Slow Stage Early roundUp dyadic listed_round bucket)
variable {R P : ℕ → ℕ} {X Y : Type}
open SigmaReach (afterAt observe row level startAt nextAt box bounds)
open SigmaRemove (Enough)

structure Ready (s : Series u N) (p : ℕ → ℕ) : Prop where
  enough : Enough s
  middle : ∀ᶠ i in u,2*s.M i≤p i ∧ 2*p i≤5*s.M i

def Room (s : Series u N) (b : ℕ → ℕ) := ∀ᶠ i in u,2*b i ≤ s.M i

lemma Room.zero (s : Series u N) : Room s 0 := .of_forall fun i => by simp

lemma Room.mono (v : Room s a) (e : ∀ᶠ i in u,b i≤a i) : Room s b :=
  (v.and e).mono fun _ h => (Nat.mul_le_mul_left 2 h.2).trans h.1

lemma Ready.center (z : Ready s p) (x : Room s b) : Middle s (p+b) := by
  filter_upwards [x,z.middle] with i a h
  simp only [Pi.add_apply]
  omega

lemma Ready.plane (z : Ready s p) (L : Tendsto N u atTop) (x : Room s b) :
    (s.track (z.center x).center).Plane L :=
  SigmaRemove.plane L z.enough (z.center x)

def Slice (u : Ultrafilter ℕ) (M : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) (b : ℕ → ℕ) :=
  ∃ (s : Series u M) (p : ℕ → ℕ),Ready s p ∧ Room s b ∧ afterAt s.A p=A ∧ afterAt s.Q p=Q

structure Album (u : Ultrafilter ℕ) (N : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) : Prop where
  top : Tendsto N u atTop
  get : ∀ b,Dash u N b → ∃ M,Close u N M ∧ Slice u M A Q b

lemma Slice.mono (v : Slice u M A Q a) (e : ∀ᶠ i in u,b i≤a i) : Slice u M A Q b := by
  obtain ⟨s,p,h,y,x,z⟩ := v
  exact ⟨s,p,h,y.mono e,x,z⟩

lemma Album.collect (z : Album u N A Q) {r : ℕ → ℕ → ℕ} (g : ∀ j,Dash u N (r j)) :
    ∃ M,Close u N M ∧ ∀ j,Slice u M A Q (r j) := by
  obtain ⟨a,h,q⟩ := dominate z.top g
  obtain ⟨M,c,v⟩ := z.get a h
  exact ⟨M,c,fun j => v.mono (q j)⟩

#print axioms Room.zero
#print axioms Room.mono
#print axioms Ready.center
#print axioms Ready.plane
#print axioms Slice.mono
#print axioms Album.collect
end
end SigmaRange
