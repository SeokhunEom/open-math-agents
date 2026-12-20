import SigmaForecastPredict

/-! Test a sample identity by substitution at arbitrary varying indices and propagate across the first failure. -/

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

def point (u : Ultrafilter ℕ) (A Q : ℕ → ℕ → ℕ) (b : ℕ → ℕ) :=
  (variableAt u (fun i => A i (b i)),variableAt u (fun i => Q i (b i)))

def readAt (e : Duo I) (x : Vec I) (a q : ℕ) :=
  form e.1 x=(a:ℚ) ∧ form e.2 x=(q:ℚ)

lemma read (e : ℕ → Duo I) (Z : I → U u) (A Q : ℕ → ℕ → ℕ) (b : ℕ → ℕ) :
    state Z e=point u A Q b ↔
      ∀ᶠ i in u,readAt (e i) (SigmaProbes.sample Z i) (A i (b i)) (Q i (b i)) := by
  suffices ∀ x : ℕ → Vec I,
      state (lift u x) e=point u A Q b ↔
        ∀ᶠ i in u,readAt (e i) (x i) (A i (b i)) (Q i (b i)) by
    simpa only [lift_sample] using this (SigmaProbes.sample Z)
  intro x
  simp only [state,point,Prod.mk.injEq,form_lift,variableAt,mk_eq_mk,readAt,eventually_and]

omit [Fintype I] in
lemma advance {R : ℕ → ℕ → Prop}
    (z : ∀ᶠ i in u,R i 0)
    (h : ∀ b : ℕ → ℕ,(∀ᶠ i in u,b i < M i) → (∀ᶠ i in u,R i (b i)) →
      ∀ᶠ i in u,R i (b i+1)) :
    ∀ᶠ i in u,∀ j ≤ M i,R i j := by
  by_contra p
  have e := (Ultrafilter.eventually_not.mpr p).and z
  have d : ∀ᶠ i in u,∃ j,j < M i ∧ R i j ∧ ¬R i (j+1) := by
    filter_upwards [e] with i w
    by_contra! b
    apply w.1
    intro j g
    induction j with
    | zero => exact w.2
    | succ j ih => exact b _ g (ih (by omega))
  choose! f w using fun i (a : ∃ j,j < M i ∧ R i j ∧ ¬R i (j+1)) => a
  obtain ⟨i,a,b⟩ := (d.and (h f (d.mono fun i r => (w i r).1) (d.mono fun i r => (w i r).2.1))).exists
  exact (w i a).2.2 b

#print axioms read
#print axioms advance
end
end SigmaForecast
