import SigmaEchoIntegral
import SigmaEchoScale

/-! An additive height allowance gives an invariant field of coefficients on the doubled samples. -/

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

def Control (M : ℕ → ℕ) (ε : ℝ) (H : Subfield (U u)) (D : U u → U u) :=
  ∀ z∈H,∀ᶠ j in u,height ((D z).rep j) ≤ 4*height (z.rep j) + ε*rate M j

lemma controlled {ε : ℕ → ℝ} (t : Tendsto (scale M ε) (together v u) atTop)
    (e : ∀ᶠ i in v,Control M (ε i) (H i) (D i))
    (g : w∈family v H) (h : w∈small t) : action v D w∈small t := by
  rw [←all w,within t] at h
  obtain ⟨C,hC⟩ := h
  apply (within t).mpr
  refine ⟨4*C+1,?_⟩
  filter_upwards [e,show ∀ᶠ i in v,split w i∈H i from g,hC] with i a b d
  filter_upwards [a _ b,d] with j p m
  linarith only [p,m]

lemma negligible {ε : ℕ → ℝ} (l : Tendsto M u atTop)
    (h : Tendsto ε v (nhds 0)) :
    Tiny (together v u) (rate (join (fun _ => M))) (scale M ε) := by
  intro d p
  apply often.mpr
  filter_upwards [h.eventually (gt_mem_nhds p)] with i hi
  filter_upwards [(rate_top l).eventually (eventually_ge_atTop 0)] with j hj
  simp only [scale,rate,joined]
  exact mul_le_mul_of_nonneg_right hi.le hj

#print axioms Control
#print axioms controlled
#print axioms negligible
end
end SigmaEcho
