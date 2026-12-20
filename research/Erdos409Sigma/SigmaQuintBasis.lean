import SigmaQuintRows

/-! Select the basis from the captured observations, so it can be reconstructed after a return. -/

namespace SigmaQuint
noncomputable section
open Filter Finset
open scoped Classical
variable {n x b d k : ℕ} {u : Ultrafilter ℕ} {N J : ℕ → ℕ}
open SigmaTables (Broad constants)
open SigmaSieve (Chain)
open SigmaRank (Cell)
open SigmaTri (Series val source field)
open SigmaGenericPair (variableAt)
open SigmaVojta (U)
variable {A Q : ℕ → ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaBox (locus Natural)
variable {T : Set (U u)} {j : Offset u N} {x₀ : U u}
variable {I : Type} {Z : I → U u}

abbrev span (l : Tendsto N u atTop) (Z : I → U u) :=
  Submodule.span (constants l) (Set.range Z)

structure Basis (l : Tendsto N u atTop) (A Q : ℕ → ℕ → ℕ) (T : Set (U u)) (Z : I → U u) :
    Prop where
  free : LinearIndependent (constants l) Z
  holds : ∀ j,Z j∈rows l A Q T
  covers : ∀ x∈rows l A Q T,x∈span l Z

theorem basis (w : Window u N d A Q) (h : Captures l A Q T)
    (b : SigmaBox.Preserves l (locus l T) k) :
    ∃ (I : Type) (_ : Fintype I) (Z : I → U u),Basis l A Q T Z := by
  obtain ⟨D,e,s,t⟩ := exists_linearIndependent (constants l) (rows l A Q T)
  let P := Submodule.span (constants l) (locus l T)
  have : FiniteDimensional (constants l) P :=
    SigmaBox.finite_locus l h.finite (SigmaBox.generators (w.series l) h) b
  let f : D → P := fun x => ⟨x.val,Submodule.subset_span (row_locus w h (e x.property))⟩
  have li : LinearIndependent (constants l) f := LinearIndependent.of_comp P.subtype t
  have := li.finite
  refine ⟨D,Fintype.ofFinite D,Subtype.val,t,fun j => e j.property,?_⟩
  intro x hx
  unfold span
  rw [Subtype.range_coe,s]
  exact Submodule.subset_span hx

#print axioms basis
end
end SigmaQuint
