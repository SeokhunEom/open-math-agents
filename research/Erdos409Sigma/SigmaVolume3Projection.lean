import SigmaVolume3Samples

/-! Choose rows preserving each individual ultrafilter condition. -/

namespace SigmaVolume3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ} {a : ℕ → Fin 3 → ℕ}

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

theorem selectRows (g : AlgebraicIndependent (lookup l plain) (coords u (a)))
    (a' : Broad u N (a)) (s : Small u N plain c)
    (b : ∀ᶠ i in u,∀ j,a i j<N i^6) (h : Rule k K) :
    ∃ (v : Ultrafilter ℕ) (t : ℕ → Sample),(∀ i,Uniform N a c k K (t i)) ∧
      Tendsto (fun i => deg (t i)) v atTop ∧
      ∀ f : ∀ i,Entry (t i),Tendsto (fun i => witness (t i) (f i)) v u := by
  let T := {t : Sample // Uniform N a c k K t}
  obtain ⟨t₀,u₀,_⟩ := samples g a' s b h (X:=Set.univ) Filter.univ_mem 0
  let : Nonempty T := ⟨⟨t₀,u₀⟩⟩
  obtain ⟨r,e⟩ := exists_surjective_nat T
  let t := fun i => (r i).val
  have : (refineRows u t).NeBot := by
    rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    rintro ⟨X,hx,D,m⟩
    obtain ⟨z,p,q,w⟩ := samples g a' s b h hx D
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

open SigmaDouble (labels parameters nat_small along_map copiesAt)
variable {T : Set (U u)} {X : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample}

abbrev Choice (t : ℕ → Sample) := ∀ n,Entry (t n)
abbrev index (t : ℕ → Sample) (f : Choice t) (n : ℕ) := witness (t n) (f n)
abbrev first (t : ℕ → Sample) (n : ℕ) := witness (t n) 0
abbrev level (N : ℕ → ℕ) (t : ℕ → Sample) := N ∘ first t

structure Samples (u v : Ultrafilter ℕ) (N : ℕ → ℕ) (a : ℕ → Fin 3 → ℕ) (T : Set (U u))
    (k K : ℕ) (t : ℕ → Sample) : Prop where
  uniform : ∀ n,Uniform N a (labels T) k K (t n)
  growth : Tendsto (fun i => deg (t i)) v atTop
  projects : ∀ f : Choice t,Tendsto (index t f) v u

variable (e : Samples u v N a T k K t)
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

#print axioms selectRows
#print axioms Samples.head
#print axioms Samples.top
#print axioms Samples.scale
#print axioms Samples.same
end
end SigmaVolume3
