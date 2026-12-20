import SigmaPitchBuild

/-! A family of menus has total revenue at most the logarithm of the seed product up to small error. -/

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

lemma expense {s : H → ℕ} (sp : ∀ i,0< s i) :
    (∑ i,SigmaUltralog.cost (s i:ℚ))≤ log ((∏ i,s i:ℕ):ℝ) := by
  rw [Nat.cast_prod,Real.log_prod (fun i _ => by exact_mod_cast (sp i).ne')]
  refine sum_le_sum fun i _ => (cost_rad (sp i)).trans ?_
  exact log_le_nat (show 0< rad (s i) from Nat.radical_pos _) (Nat.le_of_dvd (sp i)
    (show rad (s i)∣s i from UniqueFactorizationMonoid.radical_dvd_self))

theorem account [LinearOrder I] (l : Tendsto T u atTop)
    (ax : Coordinates (Sum.elim (Z u s) (Z u x)) D)
    (q : ∀ j,Sum.elim (Z u s) (Z u x) j ∈ small l)
    (sp : ∀ᶠ n in u,∀ i,0< s n i) (yp : ∀ᶠ n in u,∀ i,0< y n i)
    {t z : I → U u} {J : Type} [Finite J] [Nonempty J]
    (c : ∀ i,Menu J (Hull (Sum.elim (Z u s) (Z u x))) (Z u x i) (t i) (z i) (fun n => y n i))
    (v : ∀ i r,r≤ i → D (.inr i) (t r)=0) (e : ∀ i r,r≤ i → D (.inr i) (z r)=0) :
    ∀ᶠ n in u,log ((∏ i,y n i:ℕ):ℝ)-log ((∏ i,s n i:ℕ):ℝ) ≤
      charge ℚ ℚ + 1/2*T n := by
  unfold Menu at c
  choose f g m a b d h using c
  have z : SigmaIncline.Along D (Z u x) f g := fun i r w => d r _ (v i r w) (e i r w)
  have k (i) : ∀ᶠ n in u,(Z u s i).rep n=(s n i:ℚ) := eventually_rep_mk ..
  have lim := SigmaIncline.estimate l ax q m a b z (by norm_num : (0:ℝ)<1/2)
  filter_upwards [sp,yp,eventually_all.mpr h,eventually_all.mpr k,lim] with n p r u₁ v₁ w
  specialize w (fun i => log (y n i:ℝ)) u₁
  simp only [v₁] at w
  rw [Nat.cast_prod,Real.log_prod (fun i _ => by exact_mod_cast (r i).ne')]
  exact (sub_le_sub_left (expense p) _).trans w

#print axioms expense
#print axioms account
end
end SigmaPitch
