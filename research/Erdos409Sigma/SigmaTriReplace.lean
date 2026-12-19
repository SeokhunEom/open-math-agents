import SigmaTriPrefix
import SigmaTriReindex

/-! Algebraic dependence on a triangular history survives pulling back the sample and expanding the shared parameters. -/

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

def history (T : Set F) (r : F) (x : Step → F) (i : Step) := T ∪ insert r (x '' Set.Iio i)

def triangular (T : Set F) (r : F) (x a : Step → F) :=
  ∀ i,a i*x i^2∈cl (history T r x i)

lemma replace {T : Set F} {r : F} {x a : Step → F} (t : triangular T r x a)
    (φ : F →+* E) (i) (B : Set E) (w : ∀ c∈T,φ c∈cl B)
    (b : φ r∈B) (q : ∀ j,j< i → φ (x j)∈B) :
    φ (a i)*φ (x i)^2∈cl B := by
  have z : φ (a i*x i^2) ∈ cl (φ.toRatAlgHom '' history T r x i) := by
    rw [cl,←adjoin_map]
    exact (map_mem_acl φ.toRatAlgHom).mpr (t i)
  have e : cl (φ.toRatAlgHom '' history T r x i) ≤ cl B := by
    unfold cl
    rw [←acl_acl (adjoin ℚ B)]
    apply acl_mono
    apply adjoin_le_iff.mpr
    rintro _ ⟨c,h,rfl⟩
    rcases h with h|rfl|⟨j,h,rfl⟩
    · exact w _ h
    · exact le_acl _ (subset_adjoin ℚ _ b)
    exact le_acl _ (subset_adjoin ℚ _ (q _ h))
  rw [←map_pow,←map_mul]
  exact e z

#print axioms replace
end
end SigmaTri
