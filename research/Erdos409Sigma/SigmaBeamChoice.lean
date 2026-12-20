import SigmaBeamTicket
import SigmaPitchChoice

/-! One rational function records the entire log of the output square prime at any fixed rational direction. -/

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
open SigmaRank (ld)
open SigmaPitch

theorem choice (h : Observation u D s a q r y) (l : Tendsto y u atTop)
    (t : ∀ᶠ i in u,0< b i) (bound : primeField u a q r ≤ small (rate_top l))
    (m : output (N u a) (N u q) (N u r)=N u b*N u y^2) :
    ∃ x∈primeField u a q r,x≠0 ∧ ld D x≠0 ∧ Pays u y x (ld D x) := by
  rcases h.ticket l (core u a q r) bound m with ⟨p,v⟩|⟨x,d,j,k⟩
  · refine ⟨_,m ▸ included u a q r,?_,nonzero p,regular_price h.py t v p⟩
    exact mul_ne_zero (mk_ne_zero.mpr (t.mono fun _ e => Nat.cast_ne_zero.mpr e.ne'))
      (pow_ne_zero 2 (prime_nz h.py))
  exact ⟨x,d,j.1,nonzero k,unit_price h.py j k⟩

#print axioms choice
end
end SigmaBeam
