import SigmaReverseExtend
import SigmaReverseRich

/-! The two primes over the zero state give the three initial powers. -/

namespace SigmaReverse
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
open SigmaCertificates (base height_bound)
open SigmaPlaneDet (columns Room room)
variable {L : Fin 18 → ℕ → ℕ}
open SigmaProjection (Slopes tuple)
open SigmaSurfaceDegree (array layers Index)
variable {k₀ : Fin 18} {j₀ : Bool}
open SigmaFrame (firstTwo three)
open SigmaCofactor (shift forward)
open SigmaLabels (Known scalars le_tables)
variable {F : Subfield (U u)} {j : ℕ}
open SigmaStateRules (onForm defined_over count cost many asState add_errors entries_eq margin)
open SigmaPlace (Window window liftFamily)
open SigmaSurfaceDegree (Tile)
open SigmaSurfaceRank (propagation restrict_pair)
variable {G H : IntermediateField F (U u)} {v : I → U u}

lemma begin_three (h : F≤constants l) (f : Window a q r b P Q)
    (v : ∀ᶠ i in u,(r i).Coprime (b i))
    (t : AlgebraicIndependent (constants l) (pair u a q)) (n : near u N r) :
    Rich l (three F a q r) a q 3 := by
  let L := fun (j : Fin 3) (i : ℕ) => r i^j.val
  have val (j : Fin 3) : variableAt u (L j)=variableAt u r^j.val := by
    simp only [L,variableAt,Nat.cast_pow,←map_pow]
    rfl
  refine ⟨subset_adjoin _ _ (by simp),subset_adjoin _ _ (by simp),Fin 3,inferInstance,
    L,1050*2,by simp,?_,?_,?_⟩
  · intro j
    rw [val]
    exact pow_mem (SigmaFrame.three_mem _ _ _ _).2 _
  · filter_upwards [height_bound l n,n] with i p g
    intro j
    rw [pow_mul]
    exact (Nat.pow_le_pow_right g.1 (show j.val≤2 by omega)).trans (Nat.pow_le_pow_left p _)
  intro M
  have m : LinearIndependent (constants l) (SigmaProjection.mon (m:=M) (pair u a q)) := by
    have z := (IntermediateField.ai_iff_li_monomials.mp t).comp (SigmaTilt.exps (m:=M))
      SigmaTilt.distinct
    convert! z using 1
    funext i
    rw [Function.comp_apply,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_bool]
    rfl
  have k (j : Bool) : pair u a q j∈SigmaTables.Surface l (pair u a q) :=
    subset_adjoin _ _ (Set.mem_range_self j)
  have w := SigmaBothPlaces.free f v m (fun j => mul_mem (pow_mem (k true) _) (pow_mem (k false) _))
  convert! lower h w using 1
  funext j
  simp only [layer,val,SigmaBothPlaces.three]

#print axioms begin_three
end
end SigmaReverse
