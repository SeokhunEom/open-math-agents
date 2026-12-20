import SigmaFerryPositive

/-! All fresh one-dimensional splits over a fixed field of bounded cost form a countable well-ordered family. -/

namespace SigmaFerry
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta hiding ratio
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
open SigmaContact (source output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)
open SigmaPitch (enlarge Pays)
open SigmaEcho (Response Low Control Data Motion)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
open SigmaQuota (line Wins Row slope)
open SigmaLookup (Base)
open SigmaBeam (Observation)
variable {w₀ : ℕ}
open SigmaSequence (desk Fuel Ledger)
open SigmaQuota (Cells primes)
variable {I : Type} [LinearOrder I] [WellFoundedLT I]
variable {Q R A B Y : I → ℕ → ℕ} {S : Set (U u)} {v : ℝ}

theorem countable (g : Fuel l S v) (t : (Base l : Set (U u))⊆S)
    (h : ∀ i,Step u M (A i) (Q i) (R i) (Y i) (B i))
    (k : ∀ i,Fresh (desk S (primes u Q) i) (A i) (Q i) (R i)) : Countable I := by
  refine SigmaFort.countable (x:=primes u Q) g fun i => active (h i) l ?_ (k i)
  exact fun _ b => subset_adjoin ℚ _ (.inl (t b))

lemma cell {n a q r y b : ℕ} (h : SigmaQuota.Cell n a q r y b) :
    a≤ n^(SigmaQuota.degree+1) ∧ q≤ n^(SigmaQuota.degree+1) ∧ r≤ n^(SigmaQuota.degree+1) := by
  have z := SigmaQuota.degree_pos
  obtain ⟨_,_,_,p,k,g⟩ := h.box
  exact ⟨(Nat.le_self_pow z.ne' _).trans p,(Nat.le_self_pow z.ne' _).trans k,
    (Nat.le_self_pow z.ne' _).trans g⟩

lemma step (h : Cells u M a q r y b) (l : Tendsto M u atTop) :
    Step u M a q r y b :=
  ⟨(h.check l).pa,(h.check l).pq,(h.check l).pr,(h.check l).py,
    h.mono fun _ g => g.dis,(h.check l).high,(h.check l).bn,⟨_,h.mono fun _ g => cell g⟩,(h.check l).eq⟩

theorem all (g : Fuel l S v) (t : (Base l : Set (U u))⊆S)
    (h : Ledger M S A Q R Y B) : Countable I := by
  refine countable g t (fun i => step (h.entries i) l) (fun i => ?_)
  exact ⟨h.known i,h.partner i,(h.fresh i).1,(h.fresh i).2.1,(h.fresh i).2.2⟩

#print axioms countable
#print axioms cell
#print axioms step
#print axioms all
end
end SigmaFerry
