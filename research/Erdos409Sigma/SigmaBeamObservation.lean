import SigmaBeamLarge

/-! Differential data at a rational slope for distinct primes with no upper size restriction. -/

namespace SigmaBeam
noncomputable section
open SigmaSpin SigmaContact Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog SigmaVojta
open scoped Classical
open SigmaPlace
open SigmaGenericPair (variableAt)
open SigmaLookup (rate rate_top)
open SigmaLocalization (weight drop weigh valuation)
open Real (log)
variable {u : Ultrafilter ℕ} {s : ℚ} {V a q r y b : ℕ → ℕ}
variable {x z w : U u} {m n : ℕ} {P : Subfield (U u)} {D : Derivation ℚ (U u) (U u)}
open SigmaBeacon (Ready Size)

structure Observation (u : Ultrafilter ℕ) (D : Derivation ℚ (U u) (U u)) (s : ℚ)
    (a q r y : ℕ → ℕ) : Prop where
  live : ∀ᶠ i in u, Large s (a i) (q i) (r i)
  aq : ∀ᶠ i in u,(a i).Prime
  pq : ∀ᶠ i in u,(q i).Prime
  pr : ∀ᶠ i in u,(r i).Prime
  py : ∀ᶠ i in u,(y i).Prime
  nonzero : s≠0
  valid : 1+s≠0
  ca : D (N u a)=(-2*(1+s)) • N u a
  cq : D (N u q)=N u q
  cr : D (N u r)=s • N u r
variable (h : Observation u D s a q r y)

include h

lemma Observation.nz : source (N u a) (N u q) (N u r)≠0 :=
  mul_ne_zero (prime_nz h.aq) (pow_ne_zero _ (mul_ne_zero (prime_nz h.pq) (prime_nz h.pr)))

lemma Observation.alive : ¬Vanishes u y (N u q) ∨ ¬Vanishes u y (N u r) := by
  by_cases t : ∀ᶠ i in u, q i≠y i
  · exact .inl (one_alive h.py h.pq t)
  right
  apply one_alive h.py h.pr
  filter_upwards [h.live,Ultrafilter.eventually_not.mpr t] with i g m
  have n := g.2.1.2.2
  exact (not_not.mp m) ▸ n.symm

#print axioms Observation.nz
#print axioms Observation.alive
end
end SigmaBeam
