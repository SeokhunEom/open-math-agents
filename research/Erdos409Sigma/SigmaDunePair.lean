import SigmaDuneKnown

/-! If the unsquared prime of a balanced triple is in the field, both squared primes also belong to it. -/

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

lemma Seed.low (s : Seed l t) (g : Triples u 8 M x a q y b)
    (h : normal u x a q∈base l t) (e : N u a∈base l t)
    (d : ∀ᶠ i in u,x i< q i) : N u x∈base l t ∧ N u q∈base l t := by
  have v := SigmaReef.product g (le_acl _ h) (le_acl _ e)
  rw [acl_base] at v
  have m : N u (fun i => a i+1)∈base l t := by
    rw [N_add,one]
    exact add_mem e (one_mem _)
  exact s.double (y:=y) (b:=b)
    ((g.and d).mono fun _ k => SigmaAccord.convert_cell k.1 k.2) v m

theorem Seed.paired (s : Seed l t) (g : Triples u 8 M x a q y b)
    (h : normal u x a q∈base l t) (e : N u a∈base l t) :
    N u x∈base l t ∧ N u q∈base l t := by
  by_cases d : ∀ᶠ i in u,x i< q i
  · exact s.low g h e d
  have r := Ultrafilter.eventually_not.mpr d
  rw [normal_swap] at h
  exact (s.low g.swap h e ((g.and r).mono fun _ p =>
    lt_of_le_of_ne (not_lt.mp p.2) p.1.qx)).symm

#print axioms Seed.low
#print axioms Seed.paired
end
end SigmaDune
