import SigmaDuneOne

/-! Resolve a product of two unknown squared primes using a single broad coordinate. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)

open SigmaVolumeModel SigmaRelativeBudget SigmaVolumeTest
open SigmaDouble (lift Samples Sample index Choice column level shifted modulus offset slope
  Accounts source rationalDer carrier closureOf matches_pair Match)
open SigmaTables (Partial Surface constants input coords plain Broad)
open SigmaLookup (lookup)
open SigmaGenericPair (variableAt pair)
open SigmaCopies (pull pull_at)
open SigmaUltralog (Z)

open IntermediateField OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaTables (constantField)
open SigmaRank (ld)
open SigmaReef (Triples Single Double Fits Credit)
open SigmaQuota (Cells enters lower Earns)
open SigmaPlace (prime_nz)
open SigmaCargo (Pair normal normal_swap one)
variable {u : Ultrafilter ℕ} {M t x a c q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {E : IntermediateField ℚ (U u)} {D : Derivation ℚ (U u) (U u)}
variable {w : ℕ} {ε : ℝ}

theorem Seed.double (s : Seed l t) (h : Double u 8 M x a c y b)
    (p : N u x*N u a∈base l t) (j : N u c∈base l t) :
    N u x∈base l t ∧ N u a∈base l t := by
  have d : Fits u 8 M x a c y b := h.mono fun _ k => SigmaAccord.paired k
  have r : ∀ᶠ i in u,x i< M i^6 := by
    filter_upwards [h] with i e
    exact below (show 1<M i by have := e.level;omega)
      ((Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ e.ap) 2).trans
        ((Nat.le_mul_of_pos_left _ e.cp).trans e.cap))
  have m := s.split d (relax l r) (by rwa [mul_comm]) j r (h.mono fun _ e => e.high)
  have z := (base l t).div_mem p m
  rw [mul_div_cancel_left₀ _ (show N u x≠0 from prime_nz (h.mono fun _ e => e.px))] at z
  exact ⟨m,z⟩

#print axioms Seed.double
end
end SigmaDune
