import SigmaDuneCapture

/-! Capture an unknown prime from a known product once a qualifying output has a large square divisor. -/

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

lemma acl_base (l : Tendsto M u atTop) (t : ℕ → ℕ) : (base l t).acl=base l t := acl_acl _

theorem Seed.split (s : Seed l t) (h : Fits u w M x a c y b)
    (bound : ∀ᶠ i in u,x i≤ M i^w)
    (p : N u a*N u x∈base l t) (j : N u c∈base l t)
    (r : ∀ᶠ i in u,x i< M i^6) (k : ∀ᶠ i in u,M i< y i) :
    N u x∈base l t := by
  by_contra f
  exact s.closed (q:=x) (h.mono fun _ e => e.px.pos) r zero_lt_one
    (SigmaReef.credit l h (le_acl _ p) (le_acl _ j) (by rwa [acl_base]) bound
      zero_le_one (SigmaReef.high l k))

#print axioms acl_base
#print axioms Seed.split
end
end SigmaDune
