import SigmaDuneDependence

/-! The only unaccounted split of a known state has two independent squared primes over the seed. -/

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

theorem Seed.triple (s : Seed l t) (g : Cells u M a q r y b)
    (p : Triples u 8 M q a r y b) (h : normal u q a r∈base l t)
    (dep : N u r∈SigmaQuota.line (base l t) (N u q)) :
    N u a∈base l t ∧ N u q∈base l t ∧ N u r∈base l t ∧ N u b*N u y^2∈base l t := by
  have a₁ : N u a∈base l t := by
    by_contra n
    have q₀ : N u q∉base l t := fun e => n (s.left p.swap ((normal_swap u q a r) ▸ h) e).2
    have r₀ : N u r∉base l t := fun e => n (s.left p h e).2
    exact s.no_fresh g p ⟨le_acl _ h,dep,by rwa [acl_base],by rwa [acl_base],by rwa [acl_base]⟩
  obtain ⟨q₁,r₁⟩ := s.paired p h a₁
  refine ⟨a₁,q₁,r₁,?_⟩
  rw [←(g.check l).eq,SigmaContact.output,SigmaContact.G,SigmaContact.G]
  repeat' first | assumption | apply add_mem | apply sub_mem | apply pow_mem | apply mul_mem | apply one_mem

#print axioms Seed.triple
end
end SigmaDune
