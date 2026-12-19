import SigmaTallLayout
import SigmaPaintCompress

/-! Pack observations and sample arbitrarily many points in the same fiber. -/

namespace SigmaTall
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cubic slope disc nextVal vanish common simple invariant invariant_pos invariant_size
  cast_cubic cast_slope cast_cross cast_next ord_strict unit_of unit_nat fee_bound ld at_fixed next_diff
  ld_div ld_pow diff_cubic diff_disc profit ord_prod select_bound)
open Finset
variable {width : ℕ}
open SigmaTri (cl prior contained zero shared)

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → (Step width) → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
open SigmaPaint (Sparse)
variable {J : Type} {c : ℕ → J} {f : ℕ → (Slot width) → ℕ}

abbrev Sample := ℕ × (Σ m : ℕ,Fin (m+1) → ℕ)
abbrev deg (t : Sample) := t.1
abbrev Entry (t : Sample) := Fin (t.2.1+1)
abbrev witness (t : Sample) : Entry t → ℕ := t.2.2

structure Uniform (N : ℕ → ℕ) (a : ℕ → (Slot width) → ℕ) (c : ℕ → J) (t : Sample) : Prop where
  common : ∀ i j,N (witness t i)=N (witness t j)
  label : ∀ i j,c (witness t i)=c (witness t j)
  sparse : Sparse (a ∘ witness t) (deg t) 2

def Packets (u : Ultrafilter ℕ) (N : ℕ → ℕ) (a : ℕ → (Slot width) → ℕ) (c : ℕ → J) :=
  ∀ {X : Set ℕ}, X∈u → ∀ d,∃ t,Uniform N a c t ∧ d=deg t ∧ ∀ i,witness t i∈X

def refineRows (u : Ultrafilter ℕ) (t : ℕ → Sample) : Filter ℕ where
  sets := {Y | ∃ X∈u,∃ D,∀ i,D ≤ deg (t i) → (∀ j,witness (t i) j∈X) → i∈Y}
  univ_sets := ⟨Set.univ,Filter.univ_mem,0,fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro A B ⟨X,hx,D,h⟩ s
    exact ⟨X,hx,D,fun i b v => s (h i b v)⟩
  inter_sets := by
    rintro A B ⟨X,hx,D,h⟩ ⟨Y,hy,E,g⟩
    exact ⟨X ∩ Y,inter_mem hx hy,max D E,fun i b v => ⟨h i (le_of_max_le_left b)
      (fun j => (v j).1),g i (le_of_max_le_right b) (fun j => (v j).2)⟩⟩

theorem selectRows (samples : Packets u V f c) :
    ∃ (v : Ultrafilter ℕ) (t : ℕ → Sample),(∀ i,Uniform V f c (t i)) ∧
      Tendsto (fun i => deg (t i)) v atTop ∧
      ∀ f : ∀ i,Entry (t i),Tendsto (fun i => witness (t i) (f i)) v u := by
  let T := {t : Sample // Uniform V f c t}
  obtain ⟨t₀,u₀,_⟩ := samples (X:=Set.univ) Filter.univ_mem 0
  let : Nonempty T := ⟨⟨t₀,u₀⟩⟩
  obtain ⟨r,e⟩ := exists_surjective_nat T
  let t := fun i => (r i).val
  have : (refineRows u t).NeBot := by
    rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    rintro ⟨X,hx,D,m⟩
    obtain ⟨z,p,q,w⟩ := samples hx D
    obtain ⟨i,hi⟩ := e ⟨z,p⟩
    have q' : t i=z := congrArg Subtype.val hi
    apply m i
    · rw [q']
      exact q.le
    rw [q']
    exact w
  refine ⟨Ultrafilter.of (refineRows u t),t,fun i => (r i).property,?_,?_⟩
  · apply tendsto_atTop.2
    intro D
    exact Ultrafilter.of_le _ (show {i | D ≤ deg (t i)}∈refineRows u t from
      ⟨Set.univ,Filter.univ_mem,D,fun _ v _ => v⟩)
  intro f X hx
  exact Ultrafilter.of_le _ (show {i | witness (t i) (f i)∈X}∈refineRows u t from
    ⟨X,Ultrafilter.mem_coe.mp hx,0,fun i _ v => v (f i)⟩)
end

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → (Step width) → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
open SigmaPaint (Sparse)
variable {J : Type} {c : ℕ → J} {f : ℕ → (Slot width) → ℕ}

abbrev tags (T : Set (U u)) (i : ℕ) (j : T) := j.val.rep i
variable {t : ℕ → Sample} {X : U u}

abbrev Choice (t : ℕ → Sample) := ∀ n,Entry (t n)
abbrev index (t : ℕ → Sample) (f : Choice t) (n : ℕ) := witness (t n) (f n)
abbrev first (t : ℕ → Sample) (n : ℕ) := witness (t n) 0
abbrev level (N : ℕ → ℕ) (t : ℕ → Sample) := N ∘ first t

structure Samples (u v : Ultrafilter ℕ) (N : ℕ → ℕ) (a : ℕ → (Slot width) → ℕ) (T : Set (U u))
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
end

#print axioms selectRows
#print axioms Samples.top
#print axioms Samples.same
end
end SigmaTall
