import SigmaTriPrice

/-! The determinant lower bound only charges the prime support of the anchor product. -/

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
variable {I H : Type} [Fintype I] [Fintype H] {X d N₀ : ℕ}
variable {x a y b : I → ℕ} {s : H → ℕ}

omit [Fintype H] in
lemma offers (g : ∀ i, Cell N₀ (x i) (a i) (y i) (b i)) (dvd : ∀ j,s j∣d)
    (v : Place ℚ) : ∃ c, benefit (∏ i, y i) d 1 v ≤
      log (v.abv (weights x a c))-penalty v (view s x a c) := by
  let w := ∏ i, y i
  cases v with
  | inf v =>
    refine ⟨fun _ => .base,?_⟩
    have z : weights x a (fun _ => .base)=1 := by simp [weights,volume,factor]
    unfold benefit
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),
      ← Int.cast_natCast (R:=ℚ) w,inf_log,Int.cast_natCast,sub_self,zero_add,z]
    exact sub_le_sub_left (le_trans (penalty_le ..) (fee_nn ..)) _
  | fin v =>
    unfold benefit
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h; cases h)),
      zero_sub,map_one,Real.log_one,add_zero,←Int.cast_natCast (R:=ℚ) w]
    exact shop g dvd v

lemma lower (g : ∀ i, Cell N₀ (x i) (a i) (y i) (b i)) (sp : ∀ j,0 < s j) (L : ℝ)
    (h : ∀ sel : Place ℚ → I → Chart, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (weights x a (sel v))) - penalty v (view s x a (sel v))) ≤ L) :
    profit (∏ j,s j) y ≤ L := by
  apply select_bound (view s x a) (weights x a) _ (prod_pos fun j _ => sp j)
    (offers g (fun j => dvd_prod_of_mem _ (mem_univ j))) L h
  intro c j
  cases j with
  | inl j => exact (show (s j:ℚ)≠0 by exact_mod_cast (sp j).ne')
  | inr i => exact (g i).point_ne (c i)

#print axioms offers
#print axioms lower
end
end SigmaTri
