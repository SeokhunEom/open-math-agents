import SigmaSequenceAncestors
import SigmaSequenceRestrict

/-! All finite observations in a well-ordered history obey the same budget. Only countably many have positive price. -/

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

variable [WellFoundedLT I]

theorem Ledger.budget (h : Ledger M S B Q R Y P)
    (f : Fuel l S v) (y : 2≤ C) (a : SigmaQuota.Limit l C) :
    Budget M (C*v) (prescribe u S Q R) := by
  intro s
  choose p g using h.need
  obtain ⟨t,e,w⟩ := ancestors (p:=p) (fun i => (g i).1) s
  have b := restrict (t:=t) h (fun i z => ⟨p i,w i z,g i⟩)
  refine ⟨t,e,fun δ d => ?_⟩
  obtain ⟨c,k,c₀⟩ := b.estimate f y a _ d
  exact ⟨c,fun i => extend (down S Q i) (h.fresh i.val).1 (k i),c₀⟩

theorem Ledger.countable (h : Ledger M S B Q R Y P) (f : Fuel l S v) :
    {i | 0< price M (prescribe u S Q R i)}.Countable := by
  obtain ⟨C,p,a⟩ := SigmaQuota.total l
  exact (h.budget f p a).countable l

#print axioms Ledger.budget
#print axioms Ledger.countable
end
end SigmaSequence
