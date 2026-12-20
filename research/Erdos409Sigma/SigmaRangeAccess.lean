import SigmaRangeReady

/-! Read the same entries at the local level from every sufficiently long slice. -/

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

abbrev get (A : ℕ → ℕ → ℕ) (b : ℕ → ℕ) := fun i => A i (b i)
abbrev level (A Q : ℕ → ℕ → ℕ) (b : ℕ → ℕ) := fun i => A i (b i)*Q i (b i)^2
abbrev box (N : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) := fun i => bucket (N i) (level A Q 0 i)

variable (v : Slice u N A Q b)
include v

lemma Slice.step : ∀ᶠ i in u,SigmaThreeMin.Step (N i) (get Q b i)
    (get A b i) (get Q (b+1) i) (get A (b+1) i) := by
  obtain ⟨s,p,z,h,rfl,rfl⟩ := v
  exact z.step h

lemma Slice.cap : Cap u N (get A b) (get Q b) := by
  obtain ⟨s,p,z,h,rfl,rfl⟩ := v
  exact z.cap h

lemma Slice.many : Broad u N (SigmaTables.input (get A b) (get Q b)) := by
  obtain ⟨s,p,z,h,rfl,rfl⟩ := v
  exact z.many h

lemma Slice.single :
    ∀ᶠ i in u,(get A b i).Prime ∧ (get Q b i).Prime ∧
      N i < get A b i ∧ N i < get Q b i ∧
      level A Q b i ≤ N i^5 ∧ get Q b i%3=2 := by
  obtain ⟨s,p,z,h,rfl,rfl⟩ := v
  exact z.single h

lemma Slice.boxed (L : Tendsto N u atTop) :
    ∀ᶠ i in u,0<box N A Q i ∧ box N A Q i≤N i^5 ∧ box N A Q i*N i^2≤4*level A Q b i ∧
      get A b i≤box N A Q i ∧ get Q b i≤box N A Q i := by
  obtain ⟨s,p,z,h,rfl,rfl⟩ := v
  exact z.boxed h L

lemma Slice.run : ∀ᶠ i in u,Chain (N i) (b i) (A i) (Q i) := by
  obtain ⟨s,p,z,h,rfl,rfl⟩ := v
  exact z.run h

#print axioms Slice.step
#print axioms Slice.cap
#print axioms Slice.many
#print axioms Slice.single
#print axioms Slice.boxed
#print axioms Slice.run
end
end SigmaRange
