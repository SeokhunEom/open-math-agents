import SigmaSequencePrune
import SigmaSequenceFuel

/-! The finite aggregate estimate still applies with an arbitrarily large parameter set of bounded total cost. -/

namespace SigmaSequence
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta hiding ratio
open SigmaUltralog hiding source
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaLookup (rate rate_top)
open Real (log)
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {n k m j : ℕ} {ε δ C : ℝ}
open IntermediateField OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaTri (cl prior)
open SigmaContact (source output G)
open SigmaQuota (earlier fieldAt line Replaces Cells Family primes enters lower)
open SigmaParcel (Affordable Budget Fits price available)
variable {I A : Type} [LinearOrder I]
variable {S T W : Set (U u)} {x c : I → U u} {z : A → U u}
variable {Q R B Y P : I → ℕ → ℕ} {E F : IntermediateField ℚ (U u)}
variable {a b : U u} {q r : ℕ → ℕ} {v : ℝ}

theorem Ledger.estimate [Fintype I] (h : Ledger M S B Q R Y P)
    (f : Fuel l S v) (y : 2≤ C) (a : SigmaQuota.Limit l C) :
    Affordable M (C*v) (prescribe u S Q R) := by
  obtain ⟨A,inst,z,b,g⟩ := h.prune
  intro ε e
  have p : 0< C := by linarith only [y]
  let δ := ε/(2*C)
  have d : 0<δ := by unfold δ;positivity
  obtain ⟨c,_,m,t⟩ := a g (fun i => f.1 _ (b (Set.mem_range_self i))) _ d
  have nz := (ai_sum_iff.mp g.free).1
  refine ⟨c,fun i => extend (mono b (primes u Q) i) (h.fresh i).1 (m i),?_⟩
  filter_upwards [t,f.2 b nz _ d] with j g₀ k
  apply g₀.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add_left k _ ) p.le).trans
  have w : δ*(2*C)=ε := div_mul_cancel₀ _ (by positivity)
  exact le_of_eq (by linear_combination rate M j * w)

#print axioms Ledger.estimate
end
end SigmaSequence
