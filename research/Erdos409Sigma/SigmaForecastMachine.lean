import SigmaProbesKernel
import SigmaProbesCubic
import SigmaProbesDirection

/-! A sample rule chooses two successive pairs of rational forms by a common test. -/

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

abbrev Vec (I : Type) := I → ℚ
abbrev Duo (I : Type) := Vec I × Vec I

structure Machine (I : Type) (d : ℕ) where
  box : ℕ
  bound : ℕ
  one : Vec I
  probes : Fin d → Vec I
  laws : Vec (Cube I) → Prop

variable [Fintype I]

def Machine.ok (C : Machine I d) (v : Vec I) :=
  Good C.box C.bound C.probes v

def Machine.allows (C : Machine I d) (e a b : Duo I) :=
  C.ok a.1 ∧ C.ok a.2 ∧ C.ok b.1 ∧ C.ok b.2 ∧ Fresh C.one a.2 ∧
  C.laws (equation C.one e.1 e.2 a.1 a.2) ∧ C.laws (equation C.one a.1 a.2 b.1 b.2)

def Machine.choice (C : Machine I d) (e : Duo I) :=
  if h : ∃ z : Duo I × Duo I,C.allows e z.1 z.2 then h.choose else 0

lemma Machine.chosen {C : Machine I d} {e a b : Duo I} (w : C.allows e a b) :
    C.allows e (C.choice e).1 (C.choice e).2 := by
  have h : ∃ z : Duo I × Duo I,C.allows e z.1 z.2 := ⟨(a,b),w⟩
  rw [Machine.choice,dite_eq_left h]
  exact h.choose_spec

def Machine.next (C : Machine I d) (e : Duo I) := (C.choice e).1

def Machine.run (C : Machine I d) (e : Duo I) (n : ℕ) := C.next^[n] e

lemma Machine.run_succ (C : Machine I d) (e : Duo I) (n : ℕ) :
    C.run e (n+1)=C.next (C.run e n) := Function.iterate_succ_apply' _ _ _

#print axioms Machine.chosen
#print axioms Machine.run_succ
end
end SigmaForecast
