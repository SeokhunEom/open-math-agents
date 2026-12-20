import SigmaShortRankGeneric
import SigmaStackIndependent
import SigmaStackClosure

/-! A finite-dimensional span permits changing the chosen element in every row. -/

namespace SigmaStack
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
open SigmaLinear hiding rational
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
open SigmaGenericPair (pair)
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaThreeMin (Step)
open SigmaBorder (High Scale Order)
open SigmaShortRank (pool)
variable {I J : Type} {d k m n : ℕ} {f g h : ℕ → U u} {r : ℕ → ℕ → ℚ}
variable {a q b c z w : ℕ → ℕ → ℕ}
variable {x y t : U u} {W : Submodule (constants l) (U u)}
variable (p : Stack u v)
include p

lemma Stack.span [FiniteDimensional (constants l) W]
    {B : IntermediateField (Tables (p.top l)) (U v)}
    (b : ∀ x∈W,p.copy x∈B)
    (m : ∀ j,f j∈W) : p.hom f∈B := by
  let V := Fin (finrank (constants l) W)
  let e := finBasis (constants l) W
  let C (i : V) (j : ℕ) : U u := (e.repr (⟨_,m j⟩ : W) i : constants l)
  have k : f=∑ i : V,C i*(fun _ => (e i : U u)) := by
    funext j
    have h := congrArg (fun w : W => (w : U u)) (e.sum_repr (⟨_,m j⟩ : W))
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower] at h
    rw [Finset.sum_apply]
    exact h.symm
  rw [k,map_sum]
  apply sum_mem
  intro i _
  rw [map_mul]
  have a : p.hom (C i)∈Tables (p.top l) :=
    p.tables l (fun j => SigmaTables.plain_le l plain (e.repr (⟨_,m j⟩ : W) i).property)
  exact mul_mem (B.algebraMap_mem ⟨_,a⟩) (b _ (e i).property)

lemma Stack.basis [FiniteDimensional (constants l) W] (z : Bool → U u)
    (s : ∀ x∈W,x∈(adjoin (constants l) (Set.range z)).acl) (m : ∀ j,f j∈W) :
    p.hom f∈(adjoin (Tables (p.top l)) (Set.range (p.copy ∘ z))).acl := by
  apply p.span (l:=l) (W:=W) _ m
  intro y h
  rw [Set.range_comp]
  exact carry p.copy (fun x i => p.tables (f:=fun _ => x) l
    (fun _ => SigmaTables.plain_le l plain i)) (s _ h)

#print axioms Stack.span
#print axioms Stack.basis
end
end SigmaStack
