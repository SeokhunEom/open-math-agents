import SigmaQuarticMarkCurves
import SigmaBridgeConstrain
import SigmaFourthSize
import SigmaCofactorMarks

/-! Broad fourth-power starts followed by two marked transitions are algebraically independent over table constants. -/

namespace SigmaQuarticMark
noncomputable section
open Finset Filter
open scoped Classical
open SigmaTables (Broad input constants)
open SigmaGenericPair (pair variableAt)
open SigmaOrbit (boundedHeight)
open SigmaLookup (rate)
variable {u : Ultrafilter ℕ} {N X T : ℕ → ℕ}

theorem savings (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ D : Finset (Polynomial (Polynomial ℤ)),D.card^(16*24) ≤ N →
      (∀ P∈D,SigmaAtlas.Bidegree n P) →
      (D.biUnion (inputs N)).card^(16*24) ≤ N^(16*24-1) := by
  filter_upwards [curves n,eventually_ge_atTop ((3*n+1)^(16*24)),eventually_gt_atTop 0]
    with N s b p
  intro D k e
  exact SigmaTall.absorb (h:=24) le_rfl p k b
    (card_biUnion_le_card_mul _ _ _ (fun P i => s _ (e P i)))

lemma avoid (b : Broad u N (fun i => (T i,X i)))
    (f : ∀ᶠ i in u,Case (Nat.nthRoot 24 (N i)) (T i,X i)) : SigmaCofactor.Away u N T X (16*24) := by
  intro n D w y
  have z : ∀ᶠ m in atTop,((D m).biUnion (inputs m)).card^(16*24-1+1) ≤ m^(16*24-1) := by
    filter_upwards [savings n,w] with m t s
    rw [show 16*24-1+1=16*24 by omega]
    exact t _ s (y m)
  filter_upwards [f,b _ _ z] with i t m
  rintro ⟨P,k,j⟩
  have h := mem_product.mpr (And.intro (mem_range.mpr (Nat.lt_succ_of_le t.short))
    (mem_range.mpr (Nat.lt_succ_of_le t.small)))
  exact m (mem_biUnion.mpr ⟨P,k,mem_filter.mpr ⟨h,j,t⟩⟩)

theorem independent (l : Tendsto N u atTop) (b : Broad u N (input X T))
    (f : ∀ᶠ i in u,Case (Nat.nthRoot 24 (N i)) (T i,X i)) :
    AlgebraicIndependent (constants l) (pair u X T) := by
  have h : Broad u N (fun i => (T i,X i)) :=
    b.map (fun z j => if j then z.2 else z.1) (.of_forall fun _ => rfl)
  exact SigmaTables.original (SigmaCofactor.flipped (SigmaCofactor.generic l (avoid h f)))

#print axioms savings
#print axioms avoid
#print axioms independent
end
end SigmaQuarticMark
