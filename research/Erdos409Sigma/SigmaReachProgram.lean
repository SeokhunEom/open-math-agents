import SigmaReachLaw

/-! One common table of rational rows predicts every globally subpower horizon from a fixed basis. -/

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

theorem Stage.program (st : Stage s p) (L : Tendsto N u atTop) :
    ∃ (I : Type) (_ : Fintype I) (Z : I → U u) (D : ℕ → ℕ → Duo I),
      Frame s p L Z ∧ ∀ G,Slow G →
        Program L (G ∘ N) Z (afterAt s.A p) (afterAt s.Q p) D := by
  obtain ⟨k,r⟩ := st.uniform L
  obtain ⟨I,i,Z,f⟩ := st.frame L
  have v := f.source st (Nat.succ_ne_zero k)
  obtain ⟨_,C,h⟩ := SigmaForecast.setup L f.li (fun j => SigmaReach.low st L (f.holds j))
    v.size v.nz v.high (f.basis.ge (one s p L)) (st.short L)
  obtain ⟨e,m,t,_⟩ := h.offer (f.inside st Early.zero (initial s p L))
  exact ⟨I,i,Z,fun j => (C j).run (e j),f,fun G g =>
    (f.law st v.nz r g).common h m t⟩

#print axioms Stage.program
end
end SigmaReach
