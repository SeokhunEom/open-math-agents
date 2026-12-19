import SigmaTriBudget
import SigmaLookupAll

/-! An arbitrary tuple of positive parameters of bounded height has finite total logarithmic cost. -/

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
variable {u : Ultrafilter ℕ} {T : ℕ → ℝ}
open IntermediateField
variable {I H : Type} [Fintype I] [Fintype H]
variable {s : ℕ → H → ℕ} {x a y b : ℕ → I → ℕ} {M : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLookup (rate rate_top)
variable {A : Type} [Fintype A] {s₀ : ℕ → A → ℕ} {C : ℝ} {m : ℕ} {r : ℕ → Fin m → ℕ}

lemma shared (h : ∀ j,Z u s₀ j ∈ small (rate_top l)) (p : ∀ᶠ n in u,∀ j,0< s₀ n j) :
    ∃ C : ℝ, ∀ᶠ n in u,log ((∏ j,s₀ n j:ℕ):ℝ) ≤ C*rate V n := by
  choose B hB using fun j => mk_mem_bddHeight.mp (h j)
  refine ⟨∑ j,(B j:ℝ),?_⟩
  filter_upwards [eventually_all.mpr hB,p] with n e z
  rw [sum_mul,Nat.cast_prod,Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (z j).ne')]
  apply sum_le_sum
  intro j _
  rw [←log_nat (z j).ne']
  exact e j

#print axioms shared
end
end SigmaTri
