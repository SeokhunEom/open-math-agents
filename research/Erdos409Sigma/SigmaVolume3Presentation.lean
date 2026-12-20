import SigmaVolume3Anchors

/-! Retain finitely many bounded-height constants for all charts. -/

namespace SigmaVolume3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ} {a : ℕ → Fin 3 → ℕ}

open SigmaDouble (labels parameters nat_small along_map copiesAt)
variable {T : Set (U u)} {X : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample}

variable {e : Samples u v N a T k K t} {g : I → Choice t}

open SigmaDouble (closureOf rationalDer)
variable {D : Fin 3 → Partial l}
variable {d' : Columns A I → Derivation ℚ (U v) (U v)}


open SigmaBracketBound (finite_mem base_iff)

lemma present (h : X∈field l a) :
    ∃ T : Set (U u),T.Finite ∧ T ⊆ constants l ∧ X∈closureOf (named T a) := by
  have h₀ := (base_iff (K := SigmaTables.constantField l) (A := Set.range (coords u a))
    (x := X)).mp (mem_acl.mp h)
  obtain ⟨R,f,i,m⟩ := finite_mem h₀
  let T := R ∩ (constants l : Set (U u))
  have e : R ⊆ named T a := by
    intro y hy
    rcases i hy with b|b
    · exact Or.inl ⟨hy,b⟩
    exact Or.inr b
  exact ⟨T,f.inter_of_left _,Set.inter_subset_right,
    acl_mono (adjoin.mono ℚ _ _ e) (mem_acl.mpr m)⟩

lemma finite_presentation [Finite J] {x : J → U u} (h : ∀ j,x j∈field l a) :
    ∃ T : Set (U u),T.Finite ∧ T ⊆ constants l ∧ ∀ j,x j∈closureOf (named T a) := by
  choose S f i w using fun j => present (h j)
  refine ⟨⋃ j,S j,Set.finite_iUnion f,Set.iUnion_subset i,fun j => ?_⟩
  exact acl_mono (adjoin.mono ℚ _ _ (Set.union_subset_union_left _
    (Set.subset_iUnion _ j))) (w j)

#print axioms present
#print axioms finite_presentation
end
end SigmaVolume3
