import SigmaPitchAccount

/-! Deduct the seed costs for an arbitrary mixed family of prime rows. -/

namespace SigmaPitch
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open SigmaLookup (rate rate_top)
open SigmaTri (cl prior)
variable {u : Ultrafilter ℕ} {V M : ℕ → ℕ} {k w m : ℕ}
variable {I H A : Type} [Fintype I] [Fintype H] [Fintype A]
variable {s : ℕ → H → ℕ} {x a d y b : ℕ → I → ℕ} {j : I → Option ℚ}
variable {T : ℕ → ℝ} {D : H ⊕ I → Derivation ℚ (U u) (U u)}
variable {C : ℝ} {width : ℕ}

lemma excessive {s : A → ℕ} {r : Fin m → ℕ} {y : I → ℕ} {N₀ V₀ : ℕ}
    (big : 2*(C+1) ≤ m) (h : 0 < V₀) (u : V₀ ≤ N₀^2)
    (sp : ∀ i,0 < s i) (rp : ∀ i,0 < r i) (sm : log ((∏ j,s j:ℕ):ℝ) ≤ C*log (V₀:ℝ))
    (b : ∀ i,r i ≤ N₀^width) (p : N₀^(m*(width+1))≤ ∏ i,y i) :
    log (V₀:ℝ) ≤ log ((∏ i, y i:ℕ):ℝ) - log ((∏ j,Sum.elim s r j:ℕ):ℝ) := by
  rw [Fintype.prod_sum_type]
  have t := prod_pos (s:=univ) fun j _ => sp j
  have g := prod_pos (s:=univ) fun j _ => rp j
  have a : 0 < N₀ := Nat.pos_of_ne_zero (by rintro rfl;norm_num at u;omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  have z₀ := log_le_nat (pow_pos a _) p
  rw [Nat.cast_pow,Real.log_pow] at z₀
  refine le_trans ?_ (sub_le_sub z₀ le_rfl)
  rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  have q := log_le_nat h u
  rw [Nat.cast_pow,Real.log_pow] at q
  have z := SigmaTall.expense rp b
  rw [Fintype.card_fin] at z
  have k := Real.log_nonneg (show (1:ℝ) ≤ V₀ by exact_mod_cast h)
  push_cast at q z sm ⊢
  linarith only [z,sm,mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_right big k]

def facts (f : U u → U u → U u → Option ℚ → U u) (j : I → Option ℚ) (x a d : ℕ → I → ℕ) (i : I) :=
  f (Z u x i) (Z u a i) (Z u d i) (j i)

theorem balance [LinearOrder I] (l : Tendsto T u atTop) (z : Tendsto M u atTop)
    (ax : Coordinates (Sum.elim (Z u s) (Z u x)) D)
    (q : ∀ i,Sum.elim (Z u s) (Z u x) i∈small l)
    (sp : ∀ᶠ n in u,∀ i,0< s n i)
    (p : ∀ᶠ n in u,∀ i,Row w (M n) (x n i) (a n i) (d n i) (y n i) (b n i) (j i))
    (e : ∀ i,facts (u:=u) state j x a d i∈cl (prior (Z u s) (Z u x) i))
    (h : ∀ i,facts (u:=u) extra j x a d i∈cl (prior (Z u s) (Z u x) i)) :
    ∀ᶠ n in u,log ((∏ i,y n i:ℕ):ℝ)-log ((∏ i,s n i:ℕ):ℝ) ≤
      charge ℚ ℚ + 1/2*T n := by
  have ep := SigmaCargo.constant ax e
  have hp := SigmaCargo.constant ax h
  refine account (J:=Charts w) l ax q sp (p.mono fun _ g i => (g i).positive) ?_ ep hp
  intro i
  have c : D (.inr i) (Z u x i)=1 := by
    simpa only [Sum.elim_inr,↓reduceIte] using ax.dual (.inr i) (.inr i)
  have v : Z u x i ∈ Hull (Sum.elim (Z u s) (Z u x)) :=
    axis (Sum.elim (Z u s) (Z u x)) (.inr i)
  exact build z (p.mono fun _ g => g i) (SigmaCargo.included e i) (SigmaCargo.included h i) v c
    (ep i i le_rfl) (hp i i le_rfl)

#print axioms excessive
#print axioms balance
end
end SigmaPitch
