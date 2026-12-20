import SigmaEchoIndependent

/-! The negligible-height field consists of integral test values, and excludes large natural numbers. -/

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

lemma pass (l : Tendsto M u atTop) (p : ∀ᶠ i in u,(y i).Prime)
    (b : ∀ᶠ i in u,M i≤ y i) (h : x∈Base l) : x∈place u y := by
  apply mem_place.mpr
  filter_upwards [p,b,mem_little.mp h (1/2) (by norm_num),
    l.eventually (eventually_gt_atTop 0),(rate_top l).eventually (eventually_gt_atTop 0)]
    with i t e s q m
  apply t.coprime_iff_not_dvd.mpr
  intro k
  have j : rate M i≤ SigmaDenominators.cost (x.rep i) :=
    Real.log_le_log (by exact_mod_cast q)
      (by exact_mod_cast e.trans (Nat.le_of_dvd (Rat.den_pos _) k))
  linarith only [s,m,j,cost_le (x.rep i)]

lemma above (l : Tendsto M u atTop) (b : ∀ᶠ i in u,M i≤ y i) : N u y∉Base l := by
  intro h
  have k := (SigmaDenominators.large l b).2
  exact k (constant (l:=l) (inv_mem h)).1

lemma absent (l : Tendsto M u atTop) (b : ∀ᶠ i in u,M i≤ a i)
    (p : ∀ᶠ i in u,0< q i) (h : ∀ᶠ i in u,0< r i) :
    source (N u a) (N u q) (N u r)∉Base l := by
  unfold SigmaContact.source N
  rw [←map_mul,←map_pow,←map_mul]
  have z : ∀ᶠ i in u,M i≤ a i*(q i*r i)^2 := by
    filter_upwards [b,p,h] with i e t g
    exact e.trans (Nat.le_mul_of_pos_right _ (by positivity))
  simpa only [N,Nat.cast_mul,Nat.cast_pow,Pi.mul_def,Pi.pow_def] using above l z

#print axioms pass
#print axioms above
#print axioms absent
end
end SigmaEcho
