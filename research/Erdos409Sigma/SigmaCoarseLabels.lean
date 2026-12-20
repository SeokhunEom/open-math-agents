import SigmaCoarseFading
import SigmaCoarseConstants

/-! Polynomial evaluation in the residue field can be represented by listed functions. -/

namespace SigmaCoarse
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}

open Polynomial

theorem polynomial (P : Polynomial (K p l)) :
    ∃ f : ℕ → ℚ → ℚ,Small u N plain f ∧
    ∀ (x : A p l) (a : ℕ → ℚ), liftQ u a=x.val →
    ∃ y : A p l,liftQ u (fun i => f i (a i))=y.val ∧ res p l y=aeval (res p l x) P := by
  induction P using Polynomial.induction_on with
  | C c =>
    obtain ⟨y,h,e⟩ := (show Listed c.val from c.property)
    have s : Small u N plain y.val.rep := h
    refine ⟨_,s.map (fun d (_ : ℚ) => d),fun x a t => ⟨y,mk_rep _,?_⟩⟩
    rw [aeval_C]
    exact e
  | add P Q a b =>
    obtain ⟨f,h,z⟩ := a
    obtain ⟨g,k,w⟩ := b
    refine ⟨_,(h.pair k).map (fun a (x : ℚ) => a.1 x+a.2 x),?_⟩
    intro x a t
    obtain ⟨y,d,v⟩ := z x a t
    obtain ⟨y',d',v'⟩ := w x a t
    refine ⟨y+y',?_,by rw [map_add,map_add,v,v']⟩
    change liftQ u ((fun i => f i (a i))+(fun i => g i (a i)))=y.val+y'.val
    rw [map_add,d,d']
  | monomial n c H =>
    obtain ⟨f,h,z⟩ := H
    refine ⟨_,h.map (fun f (a : ℚ) => f a*a),?_⟩
    intro x a t
    obtain ⟨y,d,v⟩ := z x a t
    refine ⟨y*x,?_,?_⟩
    · change liftQ u ((fun i => f i (a i))*a)=y.val*x.val
      rw [map_mul,d,t]
    rw [pow_succ,←mul_assoc,map_mul,map_mul,aeval_X,v]

#print axioms polynomial
end
end SigmaCoarse
