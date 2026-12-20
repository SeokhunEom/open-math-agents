import SigmaEchoExtract

/-! A large allowance pays directly for the normalized prime, and any response is monotone in its multiplier. -/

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

lemma Response.mono {ε : ℝ} (p : 0≤ε) (e : c≤ d)
    (h : Response M c ε H D x) : Response M d ε H D x := by
  obtain ⟨m,n,a,b,y,w,g,t,f,h⟩ := h
  refine ⟨m,n,a,b,y,w,g,t,f,h.mono fun i hi => hi.trans ?_⟩
  exact mul_le_mul_of_nonneg_right e (mul_nonneg p (Real.log_natCast_nonneg _))

lemma Response.full (g : Data u M a q r y) (m : Motion H D x a q r y)
    {ε C : ℝ} (e : 2≤ C*ε) : Response M C ε H D x := by
  refine ⟨1,0,by decide,by decide,.inl one_ne_zero,N u q,m.mq,prime_nz g.pq,?_,?_⟩
  · simpa only [Int.cast_one,Int.cast_zero,zero_mul,add_zero,one_mul] using m.dq
  filter_upwards [g.pq,g.bq,eventually_rep_mk u (fun i => (q i:ℚ))] with i p h k
  rw [show (N u q).rep i=(q i:ℚ) from k,log_nat p.ne_zero,←mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right ((by norm_num : (1001/1000:ℝ)≤2).trans e)
    (Real.log_natCast_nonneg _))

#print axioms Response.mono
#print axioms Response.full
end
end SigmaEcho
