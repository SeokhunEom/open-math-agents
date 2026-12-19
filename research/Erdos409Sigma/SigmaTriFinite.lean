import SigmaTriSamples
import SigmaTablesSurface

/-! A finite set of labels suffices for the algebraicity of all six earlier states. -/

namespace SigmaTri
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Finset SigmaRank
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → Step → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
open SigmaTables (constantField constants)
open SigmaBracketBound (base_iff finite_mem)

theorem finite_base {r : U u} {x a : Step → U u} (l : Tendsto V u atTop)
    (h : ∀ i,IsAlgebraic (adjoin (constants l) (insert r (x '' Set.Iio i))) (a i*x i^2)) :
    ∃ T : Set (U u), T.Finite ∧ T ⊆ constants l ∧ triangular T r x a := by
  choose B b uB t using fun i => finite_mem
    ((base_iff (K:=constantField l) (A:=insert r (x '' Set.Iio i)) (x:=a i*x i^2)).mp (h i))
  let T := (⋃ i,B i) ∩ (constants l : Set (U u))
  refine ⟨T,(Set.finite_iUnion b).inter_of_left _,Set.inter_subset_right,?_⟩
  intro i
  have s : B i ⊆ history T r x i := by
    intro c e
    rcases uB i e with g|g
    · exact .inl ⟨Set.mem_iUnion_of_mem i e,g⟩
    exact .inr g
  exact acl_mono (adjoin.mono ℚ _ _ s) (mem_acl.mpr (t i))

#print axioms finite_base
end
end SigmaTri
