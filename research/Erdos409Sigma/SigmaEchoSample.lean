import SigmaEchoDetect
import SigmaEchoMotion
import SigmaEchoExtract

/-! A family with vanishing error has a common linear height multiplier on a set of full ultrafilter measure. -/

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

def Low (u : Ultrafilter ℕ) (M : ℕ → ℕ) (ε : ℝ) (s : U u) :=
  ∀ᶠ j in u,height (s.rep j)≤ε*rate M j

theorem sample (l : Tendsto M u atTop) (h : Tendsto ε v (nhds 0)) (p : ∀ i,0<ε i)
    (g : ∀ᶠ i in v,Data u M (a i) (q i) (r i) (y i))
    (m : ∀ᶠ i in v,Motion (H i) (D i) (s i) (a i) (q i) (r i) (y i))
    (c : ∀ᶠ i in v,Control M (ε i) (H i) (D i))
    (b : ∀ᶠ i in v,Low u M (ε i) (s i)) :
    ∃ C : ℝ,∀ᶠ i in v,Response M C (ε i) (H i) (D i) (s i) := by
  have t := top v l p
  have w := motion m
  have i := below (tends v l) t (negligible l h)
  have d := Operates.of_motion w (action_add v D) (action_mul v D)
    (fun _ a z => controlled t c a z)
  have z : combine v u s∈small t :=
    (within t).mpr ⟨1,by simpa only [one_mul,Low] using b⟩
  exact extract t (detect (tends v l) (data g) w (inf_le_right.trans i)
    inf_le_left ⟨w.ms,z⟩ d)

#print axioms Low
#print axioms sample
end
end SigmaEcho
