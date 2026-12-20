import SigmaEchoBox

/-! Divisibility by a prime power forces the numerator to pay for every factor. -/

namespace SigmaEcho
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
open SigmaContact (Flow ShortOrder box powers source output Resonance)
open SigmaLookup (Base)
open SigmaDenominators (regular cost mem_regular cost_le cost_pos nat_mem)
open SigmaSum (size size_mul size_sub)
open SigmaExcess (den_eq split_height)
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w : U u} {c d : ℝ} {p : ∀ᶠ i in u,(y i).Prime}
variable {H F : Subfield (U u)} {K : Subring (U u)} {T : ℕ → ℝ}
variable {D : U u → U u}

lemma price (p : ∀ᶠ i in u,(y i).Prime) (n : x≠0)
    (j : ℕ) (e : x/(N u y)^j∈place u y) :
    ∀ᶠ i in u,(j:ℝ)*rate y i≤ log (x.rep i).num.natAbs := by
  induction j generalizing x with
  | zero =>
    filter_upwards [mk_ne_zero.mp (show liftQ u x.rep≠0 by rwa [mk_rep])] with i hi
    rw [Nat.cast_zero,zero_mul]
    exact Real.log_nonneg (by exact_mod_cast (show 1≤ (x.rep i).num.natAbs from
      Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hi)))
  | succ k ih =>
    rw [pow_succ',←div_div] at e
    have v : Vanishes u y x := by
      have h := mul_mem e (pow_mem (show N u y∈place u y from nat_place u y y) k)
      rwa [div_mul_cancel₀ _ (pow_ne_zero k (show N u y≠0 from prime_nz p))] at h
    have a : x⁻¹∉place u y := oust p n v
    filter_upwards [ih (div_ne_zero n (prime_nz p)) e,SigmaSpin.savings p n a] with i b d
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add_left b _).trans (le_sub_iff_add_le.mp d.2)

#print axioms price
end
end SigmaEcho
