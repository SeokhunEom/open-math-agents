import SigmaTablesSparse

/-! Return indices of distinct rows in one sparse subset, preserving all properties of a prescribed event. -/

namespace SigmaTables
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
open MvPolynomial SigmaPaint
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ}
variable {f : ℕ → H → ℕ} {p : MvPolynomial H ℚ} {V : ℕ → Finset (MvPolynomial H ℚ)}

lemma packet (g : AlgebraicIndependent (lookup l plain) (coords u f))
    (a : Broad u N f) (b : ∀ᶠ i in u,∀ j,f i j<N i^m)
    {X : Set ℕ} (w : X∈u) (K d L B : ℕ) :
    ∃ n ≥ B,∃ (R : Type) (_ : Fintype R) (v : R → ℕ),
      (∀ t,v t∈X ∧ N (v t)=n) ∧ Function.Injective (f ∘ v) ∧
      n^K ≤ (Fintype.card R)^(K+1) ∧ Sparse (f ∘ v) d L := by
  obtain ⟨n,k,T,p,c,h⟩ := sparse_set g a b w K d L B
  choose v x y z using fun i : T => (mem_filter.mp (p i.property)).2
  have e : f ∘ v=Subtype.val := funext z
  refine ⟨n,k,T,inferInstance,v,fun t => ⟨x t,y t⟩,?_⟩
  rw [e,Fintype.card_coe]
  exact ⟨Subtype.val_injective,c,h⟩

#print axioms packet
end
end SigmaTables
