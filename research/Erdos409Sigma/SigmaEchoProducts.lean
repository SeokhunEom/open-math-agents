import SigmaEchoShort

/-! Multiplication adds bounds, while coefficients in the negligible-height field cost zero. -/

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

lemma Short.mul (hx : Short l c x) (hz : Short l d z) : Short l (c+d) (x*z) := by
  have m := mul_mem hx.1 hz.1
  rw [←mk_rep x,←mk_rep z,←map_mul]
  apply short_mk.mpr
  refine ⟨by rwa [map_mul,mk_rep,mk_rep],?_⟩
  refine (hx.2.add hz.2).mono (.of_forall fun i => ?_)
  rw [Pi.mul_apply]
  linarith only [size_mul (x.rep i) (z.rep i)]

lemma Short.mono (hx : Short l c x) (e : c≤ d) : Short l d x :=
  ⟨hx.1,hx.2.mono (.of_forall fun _ => sub_le_sub_left
    (mul_le_mul_of_nonneg_right e (Real.log_natCast_nonneg _)) _)⟩

lemma constant (h : x∈Base l) : Short l 0 x := by
  refine ⟨(regular l).algebraMap_mem (⟨x,h⟩:Base l),?_⟩
  refine (mem_little.mp h).mono (.of_forall fun i => ?_)
  rw [zero_mul,sub_zero,split_height,den_eq]
  exact le_add_of_nonneg_left (cost_pos _)

lemma Short.pow (h : Short l c x) (n : ℕ) : Short l (n*c) (x^n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,pow_zero]
    exact constant (one_mem _)
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul h

#print axioms Short.mul
#print axioms Short.mono
#print axioms constant
#print axioms Short.pow
end
end SigmaEcho
