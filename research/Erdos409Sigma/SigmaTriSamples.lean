import SigmaTriFilter

/-! All chosen entries have the same scale and the same values for every label. -/

namespace SigmaTri
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Finset SigmaRank
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → Step → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
open SigmaPaint (Sparse)
variable {J : Type} {c : ℕ → J} {f : ℕ → Slot → ℕ}

abbrev tags (T : Set (U u)) (i : ℕ) (j : T) := j.val.rep i
variable {t : ℕ → Sample} {X : U u}

abbrev Choice (t : ℕ → Sample) := ∀ n,Entry (t n)
abbrev index (t : ℕ → Sample) (f : Choice t) (n : ℕ) := witness (t n) (f n)
abbrev first (t : ℕ → Sample) (n : ℕ) := witness (t n) 0
abbrev level (N : ℕ → ℕ) (t : ℕ → Sample) := N ∘ first t

structure Samples (u v : Ultrafilter ℕ) (N : ℕ → ℕ) (a : ℕ → Slot → ℕ) (T : Set (U u))
    (t : ℕ → Sample) : Prop where
  uniform : ∀ n,Uniform N a (tags T) (t n)
  growth : Tendsto (fun i => deg (t i)) v atTop
  projects : ∀ f : Choice t,Tendsto (index t f) v u

variable (e : Samples u v V f T t)
include e

lemma Samples.head : Tendsto (first t) v u := e.projects (fun _ => 0)
lemma Samples.top (l : Tendsto V u atTop) : Tendsto (level V t) v atTop := l.comp e.head
lemma Samples.scale (f : Choice t) (n) : V (index t f n)=level V t n :=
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
end SigmaTri
