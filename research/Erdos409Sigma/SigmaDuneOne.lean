import SigmaDuneSplit

/-! Resolve the single squared-prime transition in the original seed field. -/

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

lemma below {x m : ℕ} (p : 1< m) (h : x^2≤ m^8) : x< m^6 := by
  rw [show 8=4*2 by decide,pow_mul] at h
  exact ((Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp h).trans_lt (Nat.pow_lt_pow_right p (by decide))

lemma relax (l : Tendsto M u atTop) (h : ∀ᶠ i in u,x i< M i^6) : ∀ᶠ i in u,x i≤ M i^8 := by
  filter_upwards [h,l.eventually (eventually_ge_atTop 1)] with i a b
  exact a.le.trans (Nat.pow_le_pow_right b (by decide))

theorem Seed.single (s : Seed l t) (h : Single u 8 M x a c y b)
    (p : N u a*N u x^2∈base l t) (j : N u c∈base l t) :
    N u x∈base l t ∧ N u a∈base l t := by
  have d : Fits u 8 M x (fun i => a i*x i) c y b :=
    h.mono fun _ k => SigmaAccord.single k.row k.pa.one_lt
  have r : ∀ᶠ i in u,x i< M i^6 := by
    filter_upwards [h] with i e
    exact below (show 1<M i by have := e.level;omega) ((Nat.le_mul_of_pos_left _ e.ap).trans
      ((Nat.le_mul_of_pos_left _ e.cp).trans e.cap))
  have m := s.split d (relax l r) (by rwa [N_mul,mul_assoc,←sq]) j r
    (h.mono fun _ e => e.high)
  have z := (base l t).div_mem p (pow_mem m 2)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (show N u x≠0 from prime_nz (h.mono fun _ e => e.px)))] at z
  exact ⟨m,z⟩

#print axioms relax
#print axioms below
#print axioms Seed.single
end
end SigmaDune
