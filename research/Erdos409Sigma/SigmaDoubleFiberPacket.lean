import SigmaDoubleFiberSparse

/-! Choose representatives of the pruned points and permit any finite enumeration. -/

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
open MvPolynomial SigmaPaint SigmaTables
open SigmaLookup (Small)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J H : Type} [Fintype H] {k m d L K : ℕ} {c : ℕ → J}
variable {f : ℕ → H → ℕ} {V : ℕ → J → Finset (MvPolynomial H ℚ)}

lemma fiber_packet (g : AlgebraicIndependent (lookup l plain) (coords u f))
    (a : Broad u N f) (s : Small u N plain c) (b : ∀ᶠ i in u,∀ j,f i j<N i^m)
    {X : Set ℕ} (w : X∈u) (K d L B : ℕ) :
    ∃ n ≥ B,∃ (j : J) (R : Type) (_ : Fintype R) (v : R → ℕ),
      (∀ t,(v t∈X ∧ c (v t)=j) ∧ N (v t)=n) ∧ Function.Injective (f ∘ v) ∧
      n^K ≤ (Fintype.card R)^(K+1) ∧ Sparse (f ∘ v) d L := by
  obtain ⟨n,k,j,T,p,vv,h⟩ := sparse_fiber g a s b w K d L B
  choose v x y z using fun i : T => (mem_filter.mp (p i.property)).2
  have e : f ∘ v=Subtype.val := funext z
  refine ⟨n,k,j,T,inferInstance,v,fun t => ⟨x t,y t⟩,?_⟩
  rw [e,Fintype.card_coe]
  exact ⟨Subtype.val_injective,vv,h⟩

omit [Fintype H] in
lemma relabel [Fintype I] [Fintype J] (e : I ≃ J) (x : J → H → ℕ)
    (h : Sparse x d L) : Sparse (x ∘ e) d L := by
  intro p hp v
  rw [Fintype.card_congr e]
  have b : (univ.filter fun i => aeval (point ((x ∘ e) i)) p = 0).card =
      (univ.filter fun i => aeval (point (x i)) p = 0).card := by
    apply Finset.card_equiv e
    simp only [mem_filter,mem_univ,true_and,Function.comp_apply,implies_true]
  rw [b]
  exact h p hp v

#print axioms fiber_packet
#print axioms relabel
end
end SigmaDouble
