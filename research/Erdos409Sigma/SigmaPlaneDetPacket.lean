import SigmaPlaneDetKernel

/-! An independent family can be tested on a square array sharing one small label. -/

namespace SigmaPlaneDet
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
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaCell (Budget Framed Scale plus rem quot)
open SigmaLinear (residue reduce_pair Batch)
variable {b z d₀ : ℕ → ℕ}
open SigmaSharp (near)
variable {M : ℕ}
variable {R S : ℕ → ℕ → Prop}
open SigmaTables (Partial)
open SigmaSharp (Walk belongs)
open SigmaGenericPair (pair)
variable {P Q : Partial l} {A T : ℕ → ℕ → ℕ}
set_option exponentiation.threshold 1100
open Matrix
open SigmaCertificates (Good Chart key Survives args floorP base integral height_bound)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℕ → ι → ℤ} {v : ℕ → K}

abbrev columnZ (u : Ultrafilter ℕ) (W : ℕ → ι → ℤ) : ι → U u :=
  fun j => integral u (fun i => W i j)

omit [DecidableEq ι] in
lemma obstruction (h : LinearIndependent (lookup l c) (columnZ u W))
    {s : ℕ → ι → ℚ} (e : Small u N c s)
    (t : ∀ᶠ i in u,s i≠0 ∧ ∑ j,s i j*(W i j:ℚ)=0) : False := by
  let b : ι → lookup l c := fun j =>
    ⟨liftQ u (fun i => s i j),read_mk.mpr (e.map fun y => y j)⟩
  have p : ∑ j,b j • columnZ u W j=0 := by
    change ∑ j,liftQ u (fun i => s i j)*liftQ u (fun i => (W i j:ℚ))=0
    simp_rw [←map_mul]
    rw [←map_sum]
    apply mk_eq_zero.mpr
    filter_upwards [t] with i hi
    rw [Finset.sum_apply]
    exact hi.2
  have z (j) : ∀ᶠ i in u,s i j=0 := by
    apply mk_eq_zero.mp
    exact congrArg (fun a : lookup l c => (a : U u)) (Fintype.linearIndependent_iff.mp h b p j)
  obtain ⟨i,g,f⟩ := (t.and (eventually_all.mpr z)).exists
  exact g.1 (funext f)

lemma packet (h : LinearIndependent (lookup l c) (columnZ u W)) (s : Small u N c v)
    {T : ℕ → Prop} (e : ∀ᶠ i in u,T i) :
    ∃ f : ι → ℕ,(∀ j,T (f j)) ∧ (∀ j k,v (f j)=v (f k)) ∧
      (Matrix.of fun i j => W (f i) j).det≠0 := by
  by_contra! t
  let A := fun j => {i : ℕ // T i ∧ v i=j}
  have b (j : K) (n : Nonempty (A j)) :
      ∃ y : ι → ℚ,y≠0 ∧ ∀ i : A j,∑ k,y k*(W i.val k:ℚ)=0 := by
    apply kernel (fun i : A j => W i.val)
    intro f
    exact t (fun i => (f i).val) (fun i => (f i).property.1)
      (fun i k => (f i).property.2.trans (f k).property.2.symm)
  choose! y r k using b
  apply obstruction h (s.map y)
  filter_upwards [e] with i hi
  let j : A (v i) := ⟨i,hi,rfl⟩
  exact ⟨r _ ⟨j⟩,k _ ⟨j⟩ j⟩

#print axioms obstruction
#print axioms packet
end
end SigmaPlaneDet
