import SigmaEchoNegligible

/-! All nine size and primality assumptions pass to the combined sample. -/

namespace SigmaEcho
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open SigmaUltralog hiding source
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (Flow ShortOrder box powers source output Resonance)
variable {u v : Ultrafilter ℕ} {M : ℕ → ℕ} {A : Type}
variable {D : ℕ → Derivation ℚ (U u) (U u)} {x z : ℕ → U u} {q r a y b : ℕ → ℕ → ℕ}
variable {w t : U (together v u)} {H : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}

def repeated (M : ℕ → ℕ) := join (fun _ => M)

lemma tends (v : Ultrafilter ℕ) (l : Tendsto M u atTop) :
    Tendsto (repeated M) (together v u) atTop := by
  apply tendsto_atTop.2
  intro b
  apply often.mpr
  simp only [repeated,joined]
  exact .of_forall fun _ => tendsto_atTop.1 l b

lemma data (g : ∀ᶠ i in v,Data u M (a i) (q i) (r i) (y i)) :
    Data (together v u) (repeated M) (join a) (join q) (join r) (join y) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply often.mpr <;>
    simp only [repeated,rate,joined]
  · exact g.mono fun _ h => h.py
  · exact g.mono fun _ h => h.pq
  · exact g.mono fun _ h => h.pr
  · exact g.mono fun _ h => h.dis
  · exact g.mono fun _ h => h.lower
  · exact g.mono fun _ h => h.high
  · exact g.mono fun _ h => h.ba
  · exact g.mono fun _ h => h.bq
  · exact g.mono fun _ h => h.br

#print axioms repeated
#print axioms tends
#print axioms data
end
end SigmaEcho
