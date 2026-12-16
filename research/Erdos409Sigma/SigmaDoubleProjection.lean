import SigmaDoublePresentation

/-! Every choice of an entry preserves the original data and agrees on all named constants. -/

namespace SigmaDouble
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
open SigmaTables (Broad plain coords input)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {N a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ}
open SigmaUltralog (Z)
open SigmaTables (constants Partial Surface)
open SigmaGenericPair (pair)
open SigmaThreeMin (Step)
variable {b r : ℕ → ℕ} {T : Set (U u)} {X Y : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample} {P Q : Partial l}

abbrev Choice (t : ℕ → Sample) := ∀ n,Entry (t n)
abbrev index (t : ℕ → Sample) (f : Choice t) (n : ℕ) := witness (t n) (f n)
abbrev first (t : ℕ → Sample) (n : ℕ) := witness (t n) 0
abbrev level (N : ℕ → ℕ) (t : ℕ → Sample) := N ∘ first t

structure Samples (u v : Ultrafilter ℕ) (N a q : ℕ → ℕ) (T : Set (U u))
    (k K : ℕ) (t : ℕ → Sample) : Prop where
  uniform : ∀ n,Uniform N a q (labels T) k K (t n)
  growth : Tendsto (fun i => deg (t i)) v atTop
  projects : ∀ f : Choice t,Tendsto (index t f) v u

variable (e : Samples u v N a q T k K t)
include e

lemma Samples.head : Tendsto (first t) v u := e.projects (fun _ => 0)
lemma Samples.top (l : Tendsto N u atTop) : Tendsto (level N t) v atTop := l.comp e.head
lemma Samples.scale (f : Choice t) (n) : N (index t f n)=level N t n :=
  (e.uniform n).common _ _

lemma Samples.same (f : Choice t) (h : X∈T) : pull (e.projects f) X=pull e.head X := by
  have w (g : ℕ → ℕ) (p : Tendsto g v u) : pull p X = liftQ v (X.rep ∘ g) := by
    rw [←SigmaCopies.pull_mk,mk_rep]
  rw [w _ (e.projects f),w _ e.head]
  exact congrArg (liftQ v) (funext fun n => congrFun ((e.uniform n).label (f n) 0) ⟨X,h⟩)

#print axioms Samples.head
#print axioms Samples.top
#print axioms Samples.scale
#print axioms Samples.same
end
end SigmaDouble
