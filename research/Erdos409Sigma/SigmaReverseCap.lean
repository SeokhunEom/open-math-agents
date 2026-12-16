import SigmaReverseDouble
import SigmaReverseInitial

/-! The determinant estimate precludes eighteen independent products even over the label field. -/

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

lemma cap {G : IntermediateField (scalars l c) (U u)}
    (s : Small u N plain c) (g : Room l a q)
    (t : AlgebraicIndependent (constants l) (pair u a q))
    (h : G ≤ (firstTwo (scalars l c) a q).acl) (w : Rich l G a q k) : k≤17 := by
  by_contra! p
  obtain ⟨x,y,I,f,L,d,b,m,z,v⟩ := w
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin 18) (β:=I) (by
    rw [Fintype.card_fin];omega)
  have j : LinearIndependent (scalars l c) (layer (m:=d+1) u a q (L ∘ e)) := by
    let E : Fin 18 × Tile (d+1) → I × Tile (d+1) := Prod.map e id
    exact (v _).comp E (Function.Injective.prodMap e.injective Function.injective_id)
  have lift (x : ℕ → ℕ) (p : near u N x) : ∀ᶠ i in u,x i ≤ base (N i)^1051 := by
    filter_upwards [p,height_bound l p] with i a b
    have z := Nat.pos_of_ne_zero (show base (N i) ≠ 0 by
      intro e
      rw [e,zero_pow (by decide : 1050≠0)] at b
      exact a.1.not_ge b)
    exact b.trans (Nat.pow_le_pow_right z (by decide))
  have m₀ : variableAt u a∈belongs l a q := SigmaSharp.source_mem l a q true
  have m₁ : variableAt u q∈belongs l a q := SigmaSharp.source_mem l a q false
  apply layers (L:=L ∘ e) (d:=d) g m₀ m₁
    (fun i => widen (le_tables s) (h (m (e i)))) (lift a g.1) (lift q g.2.1)
    (z.mono fun _ a i => a (e i))
  exact SigmaSurfaceDegree.descend_columns s t
    (fun i => h (mul_mem (m _) (mon_mem x y i.2))) j

#print axioms cap
end
end SigmaReverse
