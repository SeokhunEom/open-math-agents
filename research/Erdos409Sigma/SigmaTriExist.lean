import SigmaTriPackets
import SigmaTriAccounts

/-! Produce one filter containing every required shared row. -/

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
open SigmaTables (Broad plain coords)
open SigmaLookup (Small lookup read_mk)
open SigmaPaint (Sparse)
variable {J : Type} {c : ℕ → J} {f : ℕ → Slot → ℕ} {t : ℕ → Sample}
variable {e : Samples u v V f T t}

theorem exists_rows (g : AlgebraicIndependent (lookup l plain) (coords u f))
    (a : Broad u V f) (s : Small u V plain (tags T)) (b : ∀ᶠ i in u,∀ j,f i j< V i^6) :
    ∃ (v : Ultrafilter ℕ) (t : ℕ → Sample),Samples u v V f T t := by
  obtain ⟨v,t,h,k,j⟩ := selectRows (packets g a s b)
  exact ⟨v,t,h,k,j⟩

#print axioms exists_rows
end
end SigmaTri
