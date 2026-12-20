import SigmaDuneMixed

/-! Dichotomy for every sampled transition, including fourth powers and independently varying prime choices. -/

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

theorem Seed.row (s : Seed l t)
    (g : ∀ᶠ i in u,SigmaSail.Row (M i) (x i) (c i) (a i) (q i) (r i) (y i) (b i))
    (p : N u x∈base l t) :
    (N u a∈base l t ∧ N u q∈base l t ∧ N u r∈base l t ∧ N u c∈base l t) ∨
    (Cells u M a q r y b ∧ Triples u 8 M q a r y b ∧ Outside (base l t) a q r) := by
  rw [N_eq (g.mono fun _ e => e.output),SigmaRank.eval_state]
  by_cases v : ∀ᶠ i in u,SigmaSail.Power (M i) (x i) (a i) (q i) (r i) (y i) (b i)
  · rw [N_eq (v.mono fun _ e => e.eq),N_mul,SigmaWake.N_pow] at p
    obtain ⟨a₀,q₀,w⟩ := s.powers (SigmaSail.power v) (by decide) p
    exact .inl ⟨a₀,q₀,by rw [N_eq (v.mono fun _ e => e.double)];exact q₀,w⟩
  exact s.mixed ((g.and (Ultrafilter.eventually_not.mpr v)).mono fun _ e =>
    e.1.path.resolve_right e.2) p

#print axioms Seed.row
end
end SigmaDune
