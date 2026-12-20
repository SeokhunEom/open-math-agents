import SigmaDunePair

/-! A balanced split with just one new algebraic degree cannot occur over the seed field. -/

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

theorem Seed.no_fresh (s : Seed l t) (h : Cells u M a q r y b)
    (p : Triples u 8 M q a r y b) (z : SigmaFerry.Fresh (base l t) a q r) : False := by
  have g := SigmaFerry.step h l
  have d : (SigmaLookup.Base l : Set (U u)) ⊆ base l t :=
    fun _ e => lower (constantField l) _ (SigmaTables.initial l e)
  obtain ⟨w,n,D,ε,f,v,k,u₁⟩ := SigmaFerry.active g l d z
  have m : ∀ᶠ i in u,q i< M i^6 := by
    filter_upwards [p] with i u'
    have e := u'.cell
    exact below (show 1< M i by have := e.level;omega) ((Nat.le_mul_of_pos_left _ e.ap).trans
      ((Nat.le_mul_of_pos_left _ e.cp).trans e.cap))
  exact s.closed (q:=q) (g.pq.mono fun _ e => e.pos) m k ⟨w,n,k.le,D,f,v,u₁⟩

#print axioms Seed.no_fresh
end
end SigmaDune
