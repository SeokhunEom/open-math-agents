import SigmaReachRigid
import SigmaReachFrame

/-! Combine the packing test and one-step extension at all early indices. -/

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

lemma Frame.source (f : Frame s p l Z) (st : Stage s p) (kn : k≠0) :
    Source l (box s p) k Z :=
  ⟨f.li,fun _ => high st l (f.holds _),kn,(st.boxed l Early.zero).mono fun _ z => z.2.1⟩

lemma Frame.law (f : Frame s p l Z) (st : Stage s p) (kn : k≠0)
    (r : Ruling s p l k) (g : Slow G) :
    Law l (box s p) (G ∘ N) k Z (afterAt s.A p) (afterAt s.Q p) := by
  have eb (b : ℕ → ℕ) (m : ∀ᶠ i in u,b i < (G ∘ N) i) : Early u N b :=
    ⟨_,g,m.mono fun _ e => e.le⟩
  refine ⟨f.source st kn,f.inside st Early.zero (initial s p l),
    fun b m => (eb b m).small,?_,?_⟩
  · intro b m
    exact ⟨SigmaDouble.nat_small l (st.caps (eb b m)).1,
      SigmaDouble.nat_small l (st.caps (eb b m)).2⟩
  intro b m x y
  have h : Held s p l b := ⟨contain (f.basis.le x),contain (f.basis.le y)⟩
  have e := eb b m
  have j := h.succ st e
  refine ⟨f.inside st e.succ j,f.inside st e.succ.succ (j.succ st e.succ),
    st.edge e,st.edge e.succ,?_,r.rigid st e.succ j f.basis⟩
  intro w
  apply (st.independent e.succ l).transcendental false
  exact isAlgebraic_algebraMap (⟨_,SigmaTables.plain_le l plain w⟩ : Tables l)

#print axioms Frame.source
#print axioms Frame.law
end
end SigmaReach
