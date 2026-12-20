import SigmaDuneTriple
import SigmaSailPower

/-! The analogous criterion works for every exponent at least two with a nonzero critical polynomial. -/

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

theorem Seed.powers {k : ℕ} {P : Polynomial ℚ} (s : Seed l t)
    (g : SigmaWake.Transition u M 8 k P q a y b) (j : 2≤ k)
    (x : N u a*N u q^k∈base l t) :
    N u a∈base l t ∧ N u q∈base l t ∧ N u b*N u y^2∈base l t := by
  have m : ∀ᶠ i in u,q i< M i^6 := by
    filter_upwards [g.cap,g.cop,l.eventually (eventually_gt_atTop 1)] with i p h e
    exact below e ((Nat.pow_le_pow_right h.1 j).trans
      ((Nat.le_mul_of_pos_left _ h.2.1).trans p.2))
  have r : N u q∈base l t := by
    by_contra v
    obtain ⟨D,f,z⟩ := SigmaReef.locate (E:=base l t) (z:=N u q) (by rwa [acl_base])
    obtain ⟨i,d⟩ := g.fixed (le_acl _ x) f
    exact s.closed (q:=q) (g.cop.mono fun _ r => r.1) m zero_lt_one
      ⟨(g.sizes l).1,g.qnz,zero_le_one,D,f,z,g.earns l i (enters _ _) d z⟩
  have u₀ := (base l t).div_mem x (pow_mem r k)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ g.qnz)] at u₀
  exact ⟨u₀,r,g.out u₀ r⟩

#print axioms Seed.powers
end
end SigmaDune
