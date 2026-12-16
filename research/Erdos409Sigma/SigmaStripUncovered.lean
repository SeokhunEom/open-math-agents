import SigmaStripIdeal

/-! Every system without a cover has an ultrafilter on which each of the four columns avoids all exceptional sets. -/

namespace SigmaStripCover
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
open SigmaStrip (Probe complexity Pass)
open SigmaStripSample (Spread)
open SigmaGenericPair (Diffuse)
open SigmaSieve (Chain)

variable {n m d b e k w : ℕ} {E F : Finset Pair} {V W : Set Pair}
variable {X Y : Set ℕ} {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}
variable {j : ℕ}

def witness (N : ℕ → ℕ) (Q A : ℕ → ℕ → ℕ) (X : Set ℕ) : Filter ℕ where
  sets := {Y | Cheap N Q A (X \ Y)}
  univ_sets := by simpa using Cheap.emptySet N Q A
  sets_of_superset := by
    intro A B e s
    exact Cheap.mono e (fun i hi => ⟨hi.1,fun a => hi.2 (s a)⟩)
  inter_sets := by
    intro A B e f
    apply Cheap.mono (Cheap.union e f)
    intro i h
    by_cases y : i∈A
    · exact Or.inr ⟨h.1,fun z => h.2 ⟨y,z⟩⟩
    exact Or.inl ⟨h.1,y⟩

def Uncovered (u : Ultrafilter ℕ) (N : ℕ → ℕ) (Q A : ℕ → ℕ → ℕ) :=
  ∀ X : Set ℕ,X∈u → ¬Cheap N Q A X

theorem sample (h : ¬Cheap N Q A X) :
    ∃ u : Ultrafilter ℕ, X∈u ∧ Tendsto N u atTop ∧ Uncovered u N Q A := by
  have : (witness N Q A X).NeBot := by
    rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    change ¬Cheap N Q A (X \ ∅)
    simpa using h
  let u := Ultrafilter.of (witness N Q A X)
  have get (Y : Set ℕ) (e : Cheap N Q A (X \ Y)) : Y∈u :=
    Ultrafilter.mem_coe.mp (Ultrafilter.of_le _ (show Y∈witness N Q A X from e))
  refine ⟨u,get X (by simpa using Cheap.emptySet N Q A),tendsto_atTop.mpr ?_,?_⟩
  · intro k
    exact get {i | k≤ N i} ((Cheap.low N Q A k).mono (fun _ hx => hx.2))
  intro Y m e
  have n := get Yᶜ (e.mono (fun _ h => not_not.mp h.2))
  exact (show (Y ∩ Yᶜ).Nonempty from Filter.nonempty_of_mem
    (inter_mem (Ultrafilter.mem_coe.mpr m) (Ultrafilter.mem_coe.mpr n))).elim
    fun _ t => t.2 t.1
lemma Uncovered.excludes (s : Uncovered u N Q A) (e : Cheap N Q A X) : Xᶜ∈u :=
  (u.mem_or_compl_mem X).resolve_left (fun h => s _ h e)

lemma Uncovered.diffuse (s : Uncovered u N Q A) (b : j≤3) :
    Diffuse u N (Q j) (A j) := by
  intro S d
  apply Ultrafilter.mem_coe.mpr
  apply s.excludes (X:={i | (Q j i,A j i)∈S (N i)})
  refine ⟨1,?_⟩
  filter_upwards [d] with n e
  refine ⟨S n,∅,by simpa using e,empty n 1,?_⟩
  rintro i h rfl
  exact ⟨j,b,Or.inl h⟩

#print axioms sample
#print axioms Uncovered.excludes
#print axioms Uncovered.diffuse
end
end SigmaStripCover
