import SigmaReachStage

/-! At all subpower offsets the two-dimensional track conclusions hold simultaneously. -/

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

abbrev afterAt (A : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (i : ℕ) := tail (A i) (p i)
abbrev observe (A : ℕ → ℕ → ℕ) (p b : ℕ → ℕ) := fun i => afterAt A p i (b i)
abbrev row (s : Series u N) (p b : ℕ → ℕ) :=
  point u (afterAt s.A p) (afterAt s.Q p) b
abbrev level (s : Series u N) (p b : ℕ → ℕ) (i : ℕ) :=
  observe s.A p b i*(observe s.Q p b i)^2

lemma startAt (A : ℕ → ℕ → ℕ) (p b : ℕ → ℕ) :
    word A (p+b) 0=observe A p b := by
  funext i
  simp only [word,atZ,add_zero,Int.toNat_natCast,Pi.add_apply,observe,afterAt,tail]

lemma nextAt (A : ℕ → ℕ → ℕ) (p b : ℕ → ℕ) :
    word A (p+b) 1=observe A p (b+1) := by
  funext i
  simp only [word,atZ,Pi.add_apply,Pi.one_apply,observe,afterAt,tail]
  congr 1

variable (z : Stage s p) (eb : Early u N b)
include z eb

lemma Stage.step : ∀ᶠ i in u,SigmaThreeMin.Step (N i) (observe s.Q p b i)
    (observe s.A p b i) (observe s.Q p (b+1) i) (observe s.A p (b+1) i) := by
  simpa only [Series.track,zero_add,startAt,nextAt] using!
    (s.track (z.center eb).center).step 0

lemma Stage.single :
    ∀ᶠ i in u,(observe s.A p b i).Prime ∧ (observe s.Q p b i).Prime ∧
      N i < observe s.A p b i ∧ N i < observe s.Q p b i ∧
      level s p b i ≤ N i^5 ∧ observe s.Q p b i%3=2 := by
  simpa only [Series.track,startAt] using! (s.track (z.center eb).center).single 0

lemma Stage.independent (l : Tendsto N u atTop) :
    AlgebraicIndependent (Tables l) (pair u (observe s.A p b) (observe s.Q p b)) := by
  simpa only [Series.track,startAt] using! (z.plane l eb).free 0

lemma Stage.edge : SigmaForecast.transition (row s p b) (row s p (b+1)) :=
  SigmaBracketBound.step (z.step eb)

#print axioms startAt
#print axioms nextAt
#print axioms Stage.step
#print axioms Stage.single
#print axioms Stage.independent
#print axioms Stage.edge
end
end SigmaReach
