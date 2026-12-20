import SigmaPitchProportional
import SigmaAccordTriple

/-! Each admissible prime triple supplies split, height and output data. -/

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
open SigmaCargo (Pair)
open SigmaSpin (Room)
variable {M : ℕ → ℕ} {k : ℕ}

lemma split {M x a q y b : ℕ} (p : Pair k M x a q y b) : Split x q a :=
  ⟨p.pa.pos,p.px,p.pq,p.qx.symm,(Nat.coprime_primes p.px p.pa).mpr p.xa,
    (Nat.coprime_primes p.pq p.pa).mpr p.qa,
    (by have := p.level; have := p.low; omega),(by have := p.level; have := p.lowq; omega)⟩

lemma limit (l : Tendsto V u atTop) (h : ∀ᶠ i in u,V i≤ M i^2) :
    Tendsto M u atTop := by
  apply tendsto_atTop.2
  intro K
  filter_upwards [h,l.eventually (eventually_ge_atTop (K^2))] with i e f
  by_contra! j
  exact (Nat.pow_lt_pow_left j (by decide : 2≠0)).not_ge (f.trans e)

abbrev matchesAt (k : ℕ) (u : Ultrafilter ℕ) (M a q r y b : ℕ → ℕ) :=
  ∀ᶠ i in u,Pair k (M i) (q i) (a i) (r i) (y i) (b i)

lemma budget (p : matchesAt k u M a q r y b) (l : Tendsto y u atTop) :
    primeField u a q r≤ small (rate_top l) := by
  refine least (SigmaDouble.nat_small (k:=k) l ?_) (SigmaDouble.nat_small (k:=k) l ?_)
    (SigmaDouble.nat_small (k:=k) l ?_)
  · filter_upwards [p] with i h
    have t := pow_pos (mul_pos h.px.pos h.pq.pos) 2
    exact (Nat.le_mul_of_pos_right _ t).trans ((Nat.le_mul_of_pos_left _ (by decide : 0<3)).trans
      (h.cap.trans (Nat.pow_le_pow_left h.high.le _)))
  · exact p.mono fun _ h => h.swap.aux.2.trans (Nat.pow_le_pow_left h.high.le _)
  exact p.mono fun _ h => h.aux.2.trans (Nat.pow_le_pow_left h.high.le _)

lemma next (p : matchesAt k u M a q r y b) :
    output (N u a) (N u q) (N u r)=N u b*N u y^2 := by
  rw [SigmaCargo.advance (p.mono fun _ e => e.cell),SigmaCargo.out,SigmaCargo.liftG]
  change (N u a+1)*G (N u q)*G (N u r)-1=G (N u r)*(N u a+1)*G (N u q)-1
  ring

#print axioms split
#print axioms limit
#print axioms budget
#print axioms next
end
end SigmaPitch
