import SigmaFlatCoverRules
import SigmaFlatCoverSurfaces
import SigmaFlatCoverSubspaces

/-! Reduce the logarithmic list to an absolute bound by applying the hereditary concentration theorem before the transfer. -/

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

theorem bounded (m : ℕ) :
    ∃ k L d : ℕ, 0<k ∧ 0<L ∧ 0<d ∧ ∀ᶠ N : ℕ in atTop,
      ∃ (E : Finset ℕ) (V : Finset (Plan m)),
      E.card^(k+1) ≤ N^k ∧ V.card ≤ L ∧
      ∀ a q,Chain N (m+3) a q → (∀ j ≤ m+2,a j^9 ≤ N^10 ∧ q j^9 ≤ N^10) →
        a 0*q 0^2∈E ∨ ∃ F∈V,works d (record m a q) F := by
  obtain ⟨K,b,L,_,l,t⟩ := SigmaFlatCover.uniform (m:=2) (D:=2) (by decide) (by decide)
  obtain ⟨d,p,v⟩ := equations m b
  let k := 2*(K+(2*d+1)+1)-1
  refine ⟨k,L*d,d,by dsimp [k];omega,by positivity,p,?_⟩
  filter_upwards [t,v,eventually_ge_atTop (L^(2*(d+1))),eventually_ge_atTop 256,
    eventually_ge_atTop (2^(2*(K+(2*d+1)+1)))] with N h y r g z
  obtain ⟨E,U,w,c,i,j⟩ := h
  choose B A s m e using y
  have u : U.card^(2*(d+1)) ≤ N := (Nat.pow_le_pow_left c _).trans r
  have q := many B u (fun f _ => s f)
  have f : (E ∪ (U.biUnion B).image asState).card^(k+1) ≤ N^k := by
    dsimp [k]
    rw [Nat.sub_add_cancel (by omega)]
    exact add_errors w.le ((Nat.pow_le_pow_left card_image_le _).trans q) z
  refine ⟨_,U.biUnion A,f,?_,?_⟩
  · apply (card_biUnion_le_card_mul _ _ _ (fun i _ => m i)).trans
    exact Nat.mul_le_mul_right d c
  intro a q s n
  have S : Chain N 2 a q := ⟨fun i _ => s.1 i (by omega),fun i _ => s.2 i (by omega)⟩
  rcases j a q S (margin g S (n 0 (Nat.zero_le _))) with x|⟨P,hP,yP⟩
  · exact Or.inl (mem_union_left _ x)
  rw [entries_eq] at yP
  rcases e P a q s n ⟨(i P hP).2,(i P hP).1,yP⟩ with x|⟨F,mF,pF⟩
  · exact Or.inl (mem_union_right _ (mem_image.mpr
      ⟨_,mem_biUnion.mpr ⟨P,hP,x⟩,rfl⟩))
  exact Or.inr ⟨F,mem_biUnion.mpr ⟨P,hP,mF⟩,pF⟩

#print axioms bounded
end
end SigmaReverse
