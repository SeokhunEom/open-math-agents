import SigmaLogarithmSlice

/-! The generalized eigenspaces separate exponents of the multiplicative coordinate. -/

namespace SigmaLogarithm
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
open Module.End SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K] {d : Derivation F K K}
variable {x y : K}
variable [CharZero K] [CharZero F]

lemma grouped (a : d x=x) (b : d y=1) (v : x≠0) :
    LinearIndependent F (fun i : ℕ × ℕ => x^i.1*y^i.2) := by
  rw [linearIndependent_iff']
  intro s c e t h
  let I := s.image Prod.fst
  let J (n : ℕ) := s.filter fun i => i.1=n
  let L (i : ℕ × ℕ) := c i • (x^i.1*y^i.2)
  have m : ∀ n∈I,(∑ i∈J n,L i)∈part d (n:F) := by
    intro n _
    refine (part d (n:F)).sum_mem fun i w => ?_
    rw [←(mem_filter.mp w).2]
    exact Submodule.smul_mem _ _ (factor a b _ _)
  have p : ∑ n∈I,∑ i∈J n,L i=0 := by
    rw [←show (∑ i∈s,L i)=0 from e]
    exact sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem Prod.fst) L
  have g : iSupIndep (fun n : ℕ => part d (n:F)) :=
    (independent_maxGenEigenspace d.toLinearMap).comp Nat.cast_injective
  have z := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp g I _ m p _ (mem_image_of_mem _ h)
  let R : J t.1 → ℕ := fun i => i.val.2
  have j (i : J t.1) : i.val.1=t.1 := (mem_filter.mp i.property).2
  have u : Function.Injective R :=
    fun i k e => Subtype.ext (Prod.ext ((j i).trans (j k).symm) e)
  have w := (row b v t.1).comp R u
  refine Fintype.linearIndependent_iff.mp w (fun i => c i.val) ?_ ⟨t,mem_filter.mpr ⟨h,rfl⟩⟩
  refine Eq.trans ?_ z
  rw [←sum_attach (J t.1)]
  exact sum_congr rfl fun i _ => by simp only [Function.comp_apply,R,L,j]

#print axioms grouped
end
end SigmaLogarithm
