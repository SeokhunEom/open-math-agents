import SigmaEchoAction

/-! The height scale of an error tending to zero on the outer samples still diverges on the product. -/

namespace SigmaEcho
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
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

def scale (M : ℕ → ℕ) (ε : ℕ → ℝ) := join (fun i j => ε i * rate M j)

lemma top (v : Ultrafilter ℕ) (l : Tendsto M u atTop) {ε : ℕ → ℝ}
    (e : ∀ i,0 < ε i) : Tendsto (scale M ε) (together v u) atTop := by
  apply tendsto_atTop.2
  intro b
  apply often.mpr
  refine .of_forall fun i => ?_
  simp only [scale,joined]
  exact (tendsto_atTop.1 ((rate_top l).const_mul_atTop (e i))) b

lemma within {ε : ℕ → ℝ} (t : Tendsto (scale M ε) (together v u) atTop) :
    combine v u x∈small t ↔
      ∃ C : ℝ,∀ᶠ i in v,∀ᶠ j in u,height ((x i).rep j) ≤ C*(ε i*rate M j) := by
  unfold small
  rw [mem_bddHeight]
  apply exists_congr
  intro C
  rw [often]
  exact eventually_congr ((pair_rep v x).mono fun _ h =>
    eventually_congr (h.mono fun _ e => by
      change height ((lift v x).rep _) ≤ _ ↔ _
      rw [scale,joined,e]))

#print axioms top
#print axioms within
end
end SigmaEcho
