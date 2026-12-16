import SigmaLocalizationValuation

/-! Removing a moving prime from the numerator saves at least one logarithmic unit. -/

namespace SigmaLocalization
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (listed ringAt allowed)
variable {a q b r z c p N₁ : ℕ → ℕ} {x y t w : U u} {m d : ℕ}
open SigmaPlace (Window place mem_place prime_nz clear_mk)
open SigmaSharp (belongs)
open SigmaTables (Partial)
open Polynomial
variable {P Q : Partial l} {s : U u} {F : IntermediateField (constants l) (U u)}

lemma drop {p : ℕ} {X Y : ℚ} (h : (p:ℚ)*Y=X)
    (e : Y.den ∣ X.den) (p₀ : 0 < p) (n : X≠0) :
    log Y.num.natAbs ≤ log X.num.natAbs-log p := by
  have k : Y ≠ 0 := by intro a;rw [a,mul_zero] at h;exact n h.symm
  have g : log (X:ℝ)=log p+log (Y:ℝ) := by
    rw [←h,Rat.cast_mul,Rat.cast_natCast,Real.log_mul (by positivity)
      (by exact_mod_cast k : (Y:ℝ)≠0)]
  have b := log_le_nat Y.den_pos (Nat.le_of_dvd X.den_pos e)
  rw [SigmaSharp.signed _ k,SigmaSharp.signed _ n,SigmaExcess.den_eq,
    SigmaExcess.den_eq,SigmaDenominators.cost,SigmaDenominators.cost]
  linarith only [b,g]

def weight (u : Ultrafilter ℕ) (N : ℕ → ℕ) (x : U u) (m : ℕ) :=
  ∀ᶠ i in u,log (x.rep i).num.natAbs ≤ (m:ℝ)*rate N i

lemma weigh (l : Tendsto N u atTop) (h : x∈small (rate_top l)) :
    ∃ k,weight u N x k := by
  obtain ⟨v,t⟩ := mem_bddHeight.mp h
  obtain ⟨k,e⟩ := exists_nat_gt v
  refine ⟨k,?_⟩
  filter_upwards [t,(rate_top l).eventually (eventually_gt_atTop 0)] with i b p
  apply le_trans _ (b.trans (mul_le_mul_of_nonneg_right e.le p.le))
  rw [height_log]
  by_cases g : (x.rep i).num.natAbs = 0
  · rw [g,Nat.cast_zero,Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ max 0 (x.rep i).den from Nat.one_le_iff_ne_zero.mpr (x.rep i).den_nz |>.trans (le_max_right _ _)))
  exact log_le_nat (Nat.pos_of_ne_zero g) (le_max_left _ _)

#print axioms drop
#print axioms weigh
end
end SigmaLocalization
