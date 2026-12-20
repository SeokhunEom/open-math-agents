import SigmaPitchChoice

/-! A fourth chart added to the three prime charts earns the logarithm of the new prime. -/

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
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
variable {u : Ultrafilter ℕ} {s : ℚ} {V a q r y b : ℕ → ℕ}
variable {x z w : U u} {P : Subfield (U u)} {D : Derivation ℚ (U u) (U u)}
open SigmaSpin (input fixedPart)
open SigmaContact (output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)

def due (y : ℕ) (v : Place ℚ) :=
  arch v (log (y:ℝ)) - log (v.abv (y:ℚ))

lemma earnings (y : ℕ) : HasMean (due y) (log (y:ℝ)) := by
  have m := (hasMean_arch (P:=Place ℚ) (log (y:ℝ))).sub (hasMean_log (y:ℚ))
  rw [sub_zero] at m
  exact m

lemma at_prime (v : FinPlace ℚ) (y : ℕ) :
    due y (.fin v)=ord v (y:ℤ) := by
  rw [due,arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h;cases h)),
    zero_sub,ord,Int.cast_natCast]
  rfl

lemma at_infinity (v : NumberField.InfinitePlace ℚ) (y : ℕ) :
    due y (.inf v)=0 := by
  rw [due,arch_eq (by exact (show (Place.inf v).IsInf from rfl)),
    ←Int.cast_natCast (R:=ℚ) y,inf_log,Int.cast_natCast,sub_self]

def enlarge {J : Type} {K : Type} (f : J → K) (z : K) : Option J → K
  | none => z
  | some j => f j

theorem enhance (s : U u) (h : ∀ᶠ i in u,Split (q i) (r i) (a i)) (p : Pays u y x z) :
    ∀ᶠ i in u,Admits (enlarge (point (N u q) (N u r) (N u a) s) x)
      (enlarge (ratio s) z) i (log (y i:ℝ)) := by
  unfold Pays at p
  filter_upwards [h,p,eventually_all.mpr (lift_options s q r a)] with i g d l
  refine ⟨_,earnings (y i),fun v => ?_⟩
  by_cases j : 0< due (y i) v
  · cases v with
    | inf v => rw [at_infinity] at j; exact (lt_irrefl _ j).elim
    | fin v =>
      rw [at_prime] at j ⊢
      exact ⟨none,d v j⟩
  obtain ⟨k,e⟩ := local_price g (s.rep i) v
  refine ⟨some k,?_⟩
  rw [enlarge,enlarge,(l k).1,(l k).2]
  exact (add_le_add_left ((le_of_not_gt j).trans (le_max_right _ _ : 0≤ earn (s.rep i) v)) _).trans e

#print axioms earnings
#print axioms at_prime
#print axioms at_infinity
#print axioms enhance
end
end SigmaPitch
