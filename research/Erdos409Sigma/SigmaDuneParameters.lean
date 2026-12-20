import SigmaDuneExclude

/-! Only finitely many entries from the field of tables are needed for the whole family. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)

open SigmaVolumeModel SigmaRelativeBudget SigmaVolumeTest
open SigmaDouble (lift Samples Sample index Choice column level shifted modulus offset slope
  Accounts source rationalDer carrier closureOf matches_pair Match)
open SigmaTables (Partial Surface constants input coords plain Broad)
open SigmaLookup (lookup)
open SigmaGenericPair (variableAt pair)
open SigmaCopies (pull pull_at)
open SigmaUltralog (Z)
variable {u v : Ultrafilter ℕ} {N a q w M : ℕ → ℕ} {l : Tendsto N u atTop}
variable {T : Set (U u)} {k K : ℕ} {t : ℕ → Sample}
variable {J I A : Type} {X Y : J → U u} {s : ℕ → A → ℕ} {P Q : Partial l}
variable {e : Samples u v N a q T k K t} {g : I → Choice t}
variable {δ ε : ℝ}
open IntermediateField OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaOrbit (boundedHeight)
open SigmaIncline (Admits)
open SigmaRank (ld)

lemma parameters [Finite J] (m : ∀ j,IsAlgebraic (Surface l (pair u a q)) (X j)) :
    ∃ T : Set (U u),T.Finite ∧ T ⊆ constants l ∧ ∀ j,X j∈closureOf (carrier T a q) := by
  choose A f inc h _ using fun j => SigmaDouble.finite_parameters (m j) (m j)
  refine ⟨⋃ j,A j,Set.finite_iUnion f,Set.iUnion_subset inc,fun j => ?_⟩
  have r : carrier (A j) a q ⊆ carrier (⋃ j,A j) a q :=
    Set.union_subset_union (Set.subset_iUnion A j) (Set.Subset.rfl)
  exact acl_mono (adjoin.mono ℚ _ _ r) (h j)

#print axioms parameters
end
end SigmaDune
