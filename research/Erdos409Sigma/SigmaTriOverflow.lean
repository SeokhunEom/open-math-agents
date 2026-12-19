import SigmaTriCost
import SigmaLookupAll

/-! Six prime savings per copy exceed a shared parameter charge and one quintic starting term per copy. -/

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
variable {u : Ultrafilter ℕ} {T : ℕ → ℝ}
open IntermediateField
variable {I H : Type} [Fintype I] [Fintype H]
variable {s : ℕ → H → ℕ} {x a y b : ℕ → I → ℕ} {M : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLookup (rate rate_top)
variable {A : Type} [Fintype A] {s₀ : ℕ → A → ℕ} {C : ℝ} {m : ℕ}

lemma overflow {s : A → ℕ} {r : Fin m → ℕ} {y : I → ℕ} {N₀ V₀ : ℕ}
    (d : Fintype.card I=m*6) (big : 2*(C+1) ≤ m) (h : 0 < V₀) (u : V₀ ≤ N₀^2)
    (sp : ∀ i,0 < s i) (rp : ∀ i,0 < r i) (sm : log ((∏ j,s j:ℕ):ℝ) ≤ C*log (V₀:ℝ))
    (b : ∀ i,r i ≤ N₀^5) (p : ∀ i,N₀ ≤ y i) :
    log (V₀:ℝ) ≤ profit (∏ j,Sum.elim s r j) y := by
  rw [Fintype.prod_sum_type]
  have t := prod_pos (s:=univ) fun j _ => sp j
  have g := prod_pos (s:=univ) fun j _ => rp j
  have a : 0 < N₀ := Nat.pos_of_ne_zero (by rintro rfl;norm_num at u;omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine le_trans ?_ (floor_log a (Nat.mul_pos t g) p)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),d]
  have q := log_le_nat h u
  rw [Nat.cast_pow,Real.log_pow] at q
  have z := expense rp b
  rw [Fintype.card_fin] at z
  have k := Real.log_nonneg (show (1:ℝ) ≤ V₀ by exact_mod_cast h)
  push_cast at q z sm ⊢
  linarith only [z,sm,mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_right big k]

#print axioms overflow
end
end SigmaTri
