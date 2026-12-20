import SigmaForecastTest

/-! Every chosen form has bounded height, descends to the finite span and passes the scale bounds. -/

namespace SigmaForecast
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
variable [Fintype I] {C : ℕ → Machine I d} {e f g : ℕ → Duo I}

structure Source (l : Tendsto N u atTop) (B : ℕ → ℕ) (k : ℕ) (Z : I → U u) : Prop where
  li : LinearIndependent (constants l) Z
  high : ∀ j,Z j∈small (rate_top l)
  nz : k≠0
  size : ∀ᶠ i in u,B i≤N i^5

def Tested (l : Tendsto N u atTop) (B : ℕ → ℕ) (k : ℕ) (Z : I → U u) (x : U u) :=
  inSpan l Z x ∧ Fit u B (width k N) x

lemma Source.good (v : Source l B k Z) (s : Setup l B k Z C)
    {p : ℕ → Vec I} (f : Small u N plain p) (y : ∀ᶠ i in u,(C i).ok (p i)) :
    Tested l B k Z (form (lift u p) Z) := by
  have e := s.use _ y
  exact ⟨SigmaProbes.restrict v.li v.high f (SigmaProbes.bounded l v.nz v.size e),e⟩

lemma Source.out (v : Source l B k Z) (s : Setup l B k Z C)
    {p : ℕ → Vec I} (f : Small u N plain p) (y : ∀ᶠ i in u,Fresh (C i).one (p i)) :
    form (lift u p) Z∉constants l := by
  exact outside (SigmaShortRank.promote l v.high v.li) _ _
    (tables l (s.listed.map Machine.one)) (tables l f) s.one
      ((fresh_read (fun i => (C i).one) p).mpr y)

lemma Source.descend (v : Source l B k Z) {p : ℕ → Vec I}
    (f : Small u N plain p) (s : form (lift u p) Z∈small (rate_top l)) :
    inSpan l Z (form (lift u p) Z) :=
  SigmaProbes.restrict v.li v.high f s

#print axioms Source.good
#print axioms Source.out
#print axioms Source.descend
end
end SigmaForecast
