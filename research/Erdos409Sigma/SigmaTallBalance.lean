import SigmaTallVolume
import SigmaLookupAll

/-! One more prime per copy than the fixed power cap suffices to absorb the shared cost. -/

namespace SigmaTall
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cubic slope disc nextVal vanish common simple invariant invariant_pos invariant_size
  cast_cubic cast_slope cast_cross cast_next ord_strict unit_of unit_nat fee_bound ld at_fixed next_diff
  ld_div ld_pow diff_cubic diff_disc profit ord_prod select_bound)
open Finset
variable {width : ℕ}

section
variable {I H : Type} [Fintype I] [Fintype H] {X d N₀ : ℕ}
variable {x a y b : I → ℕ} {s : H → ℕ}

lemma floor_log (m : 0 < N₀) (p : 0 < d) (w : ∀ i,N₀ ≤ y i) :
    Fintype.card I * log (N₀:ℝ) - log (d:ℝ) ≤ profit d y := by
  have z : N₀^Fintype.card I ≤ ∏ i, y i := by
    have h := Finset.prod_le_prod (s:=univ) (f:=fun _ => N₀) (g:=y) fun i _ => w i
    simpa only [prod_const,card_univ] using h
  have t : rad d ≤ d :=
    Nat.le_of_dvd p (show rad d ∣ d from UniqueFactorizationMonoid.radical_dvd_self)
  have a := log_le_nat (pow_pos m _) z
  rw [Nat.cast_pow,Real.log_pow] at a
  exact sub_le_sub a (log_le_nat (show 0 < rad d from Nat.radical_pos _) t)

lemma expense {r : I → ℕ} (f : ∀ i,0 < r i) (h : ∀ i,r i ≤ N₀^width) :
    log ((∏ i,r i:ℕ):ℝ) ≤ Fintype.card I * ((width:ℝ)*log (N₀:ℝ)) := by
  have b := log_le_nat (prod_pos (s:=univ) fun i _ => f i)
    (prod_le_prod (s:=univ) (g:=fun _ => N₀^width) fun i _ => h i)
  rw [prod_const,card_univ,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at b
  push_cast at b
  simpa only [Nat.cast_prod] using b
end

section
variable {u : Ultrafilter ℕ} {T : ℕ → ℝ}
open IntermediateField
variable {I H : Type} [Fintype I] [Fintype H]
variable {s : ℕ → H → ℕ} {x a y b : ℕ → I → ℕ} {M : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {V : ℕ → ℕ} {l : Tendsto V u atTop}
open SigmaLookup (rate rate_top)
variable {A : Type} [Fintype A] {s₀ : ℕ → A → ℕ} {C : ℝ} {m : ℕ}

lemma overflow {s : A → ℕ} {r : Fin m → ℕ} {y : I → ℕ} {N₀ V₀ : ℕ}
    (d : Fintype.card I=m*(width+1)) (big : 2*(C+1) ≤ m) (h : 0 < V₀) (u : V₀ ≤ N₀^2)
    (sp : ∀ i,0 < s i) (rp : ∀ i,0 < r i) (sm : log ((∏ j,s j:ℕ):ℝ) ≤ C*log (V₀:ℝ))
    (b : ∀ i,r i ≤ N₀^width) (p : ∀ i,N₀ ≤ y i) :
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
end

#print axioms expense
#print axioms overflow
end
end SigmaTall
