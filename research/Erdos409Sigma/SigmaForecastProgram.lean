import SigmaForecastLaw

/-! One subpower label determines rational coefficient vectors on the entire interval. -/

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

structure Program (l : Tendsto N u atTop) (M : ℕ → ℕ) (Z : I → U u)
    (A Q : ℕ → ℕ → ℕ) (D : ℕ → ℕ → Duo I) : Prop where
  free : LinearIndependent (Tables l) Z
  small : Small u N plain D
  works : ∀ᶠ i in u,∀ j ≤ M i,readAt (D i j) (SigmaProbes.sample Z i) (A i j) (Q i j)

theorem Law.program (g : Law l B M k Z A Q) (s : Setup l B k Z C) :
    ∃ D,Program l M Z A Q D := by
  obtain ⟨f,a,t,_⟩ := s.offer g.first
  let D := fun i => (C i).run (f i)
  have v : Small u N plain D :=
    (s.listed.pair a).map fun x => x.1.run x.2
  refine ⟨D,SigmaShortRank.promote l g.source.high g.source.li,v,?_⟩
  apply advance
  · exact (read f Z A Q 0).mp t
  intro b h r
  have p : Small u N plain (fun i => D i (b i)) :=
    (v.pair (g.times b h)).map fun x => x.1 x.2
  have e := g.progress s p h ((read (fun i => D i (b i)) Z A Q b).mpr r)
  simpa only [D,Machine.run_succ,Pi.add_apply,Pi.one_apply] using!
    (read _ _ _ _ _).mp e

#print axioms Program
#print axioms Law.program
end
end SigmaForecast
