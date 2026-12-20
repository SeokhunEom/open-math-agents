import SigmaPitchFinite

/-! A unit with a pole in its logarithmic derivative pays at least a full prime. -/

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

lemma nonzero (h : x∉place u y) : x≠0 := by
  rintro rfl
  exact h (zero_mem _)

lemma multiply (e : x=z*w) :
    ∀ᶠ i in u,z.rep i*w.rep i=x.rep i := by
  apply mk_eq_iff.mp
  change liftQ u (z.rep*w.rep)=x
  rw [map_mul]
  simp only [liftQ,mk_rep,e]

lemma pole (p : ∀ᶠ i in u,(y i).Prime) (h : x∉place u y) :
    ∀ᶠ i in u, ∀ v : FinPlace ℚ, 0 < ord v (y i : ℤ) →
      ord v (y i : ℤ) ≤ log (v.abv (x.rep i)) := by
  have k : ¬Vanishes u y (x*N u y) := by
    unfold Vanishes
    rwa [mul_div_cancel_right₀ _ (show N u y≠0 from prime_nz p)]
  have g : ∀ᶠ i in u,(N u y).rep i=(y i:ℚ) := eventually_rep_mk ..
  filter_upwards [unbounded p k,p,multiply (rfl : x*N u y=x*N u y),g,away (nonzero h)]
    with i t hy m e n v j
  specialize t v j
  rw [←m,e,map_mul] at t
  have a := Real.log_nonneg t
  rw [Real.log_mul (v.abv.pos n).ne' (v.abv.pos (by exact_mod_cast hy.ne_zero : (y i:ℚ)≠0)).ne'] at a
  rw [ord,Int.cast_natCast]
  linarith only [a]

def Pays (u : Ultrafilter ℕ) (y : ℕ → ℕ) (x z : U u) :=
  ∀ᶠ i in u, ∀ v : FinPlace ℚ, 0 < ord v (y i : ℤ) →
    ord v (y i : ℤ) + fee (x.rep i) v.place ≤ log (v.abv (z.rep i))

lemma unit_price (p : ∀ᶠ i in u,(y i).Prime) (t : invertible u y x) (h : z∉place u y) :
    Pays u y x z := by
  unfold Pays
  filter_upwards [bounded t.2.1,inverse t.2.2 t.1,pole p h] with i m n g v j
  have hv : v.place.abv (x.rep i)=1 := le_antisymm (m v j) (n v j)
  rw [fee_zero hv,add_zero]
  exact g v j

#print axioms nonzero
#print axioms multiply
#print axioms pole
#print axioms unit_price
end
end SigmaPitch
