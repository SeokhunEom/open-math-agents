import SigmaRangeLaw

/-! The same coefficient sequence represents every sample-dependent subpower prefix. -/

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

theorem Album.program (st : Album u N A Q) (L : Tendsto N u atTop) :
    ∃ (I : Type) (_ : Fintype I) (Z : I → U u) (D : ℕ → ℕ → Duo I),
      Frame A Q L Z ∧ ∀ G,Dash u N G →
        Program L G Z A Q D := by
  obtain ⟨k,r⟩ := st.uniform L
  obtain ⟨I,i,Z,f⟩ := st.frame L
  have kn : 2 ≤ 4*(k+1) := by omega
  have v := f.source st kn
  obtain ⟨_,C,h⟩ := SigmaForecast.setup L f.li (fun j => SigmaRange.low st L v.nz (f.holds j))
    v.size v.nz v.high (f.basis.ge (one A Q L)) (st.short _)
  obtain ⟨e,m,t,_⟩ := h.offer (f.inside st v.nz (const st.top 0) (initial A Q L))
  exact ⟨I,i,Z,fun j => (C j).run (e j),f,fun G g =>
    (f.law st kn r g).common h m t⟩

#print axioms Album.program
end
end SigmaRange
