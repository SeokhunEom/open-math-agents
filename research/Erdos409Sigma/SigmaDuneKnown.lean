import SigmaDuneTwo

/-! If either squared prime of a balanced triple is in the field, all three primes are. -/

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

open IntermediateField hiding normal
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaTables (constantField)
open SigmaRank (ld)
open SigmaReef (Triples Single Double Fits Credit)
open SigmaQuota (Cells enters lower Earns)
open SigmaPlace (prime_nz)
open SigmaCargo (Pair normal normal_swap one)
variable {u : Ultrafilter ℕ} {M t x a c q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {E : IntermediateField ℚ (U u)} {D : Derivation ℚ (U u) (U u)}
variable {w : ℕ} {ε : ℝ}

lemma Seed.left (s : Seed l t) (g : Triples u 8 M x a q y b)
    (h : normal u x a q∈base l t) (e : N u q∈base l t) :
    N u x∈base l t ∧ N u a∈base l t := by
  have n : N u q≠0 := prime_nz (g.mono fun _ p => p.pq)
  have m := (base l t).div_mem h (pow_mem e 2)
  rw [normal,mul_pow,←mul_assoc,mul_div_cancel_right₀ _ (pow_ne_zero _ n)] at m
  have d : N u (fun i => SigmaCargo.G (q i))∈base l t := by
    rw [SigmaCargo.liftG,SigmaCargo.G]
    exact add_mem (add_mem (pow_mem e _) e) (one_mem _)
  exact s.single (y:=y) (b:=b) (g.mono fun _ p => p.cell) m d

#print axioms Seed.left
end
end SigmaDune
