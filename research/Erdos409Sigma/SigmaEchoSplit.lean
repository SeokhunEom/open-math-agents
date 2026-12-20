import SigmaEchoOperator

/-! Prime and size data for a nearly balanced split at a known input, with a critical output. -/

namespace SigmaEcho
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open SigmaUltralog hiding source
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

structure Data (u : Ultrafilter ℕ) (M a q r y : ℕ → ℕ) : Prop where
  py : ∀ᶠ i in u,(y i).Prime
  pq : ∀ᶠ i in u,(q i).Prime
  pr : ∀ᶠ i in u,(r i).Prime
  dis : ∀ᶠ i in u,q i≠r i
  lower : ∀ᶠ i in u,M i≤ a i
  high : ∀ᶠ i in u,M i≤ y i
  ba : band u M a
  bq : band u M q
  br : band u M r

structure Motion (H : Subfield (U u)) (D : U u → U u) (s : U u) (a q r y : ℕ → ℕ) : Prop where
  ma : N u a∈H
  mq : N u q∈H
  mr : N u r∈H
  ms : s∈H
  ns : 1+s≠0
  da : D (N u a)=(-2*(1+s))*N u a
  dq : D (N u q)=N u q
  dr : D (N u r)=s*N u r
  out : Vanishes u y (output (N u a) (N u q) (N u r))
  der : Vanishes u y (D (output (N u a) (N u q) (N u r)))
  field : ∀ z∈H,D z∈H
  localize : ∀ z∈H,z∈place u y → D z∈place u y

#print axioms Data
#print axioms Motion
end
end SigmaEcho
