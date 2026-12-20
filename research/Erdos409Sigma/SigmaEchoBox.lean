import SigmaEchoCube

/-! The archimedean bound for the cube extends to its entire span over the coefficient field. -/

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
open SigmaLookup (Base)
open SigmaDenominators (regular cost mem_regular cost_le cost_pos nat_mem)
open SigmaSum (size size_mul size_sub)
open SigmaExcess (den_eq split_height)
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w : U u} {c d : ℝ} {p : ∀ᶠ i in u,(y i).Prime}
variable {H F : Subfield (U u)} {K : Subring (U u)} {T : ℕ → ℝ}
variable {D : U u → U u}

lemma box_height [Algebra F K] (l : Tendsto M u atTop) (c : F≤ Base l)
    (e : ∀ t : F,(algebraMap F K t).val=t.val)
    (ha : band u M a) (hq : band u M q) (hr : band u M r)
    {A Q R X : K} (u₁ : A.val=N u a) (u₂ : Q.val=N u q) (u₃ : R.val=N u r)
    (h : X∈box F A Q R 72) : Short l (216*(1001/1000)) X.val := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,rfl⟩ := hx
    simp only [powers,Subring.coe_mul,Subring.coe_pow,u₁,u₂,u₃]
    exact cube l ha hq hr t
  | zero => exact (constant (zero_mem (Base l))).mono (by norm_num)
  | add x y _ _ hx hy => exact hx.add hy
  | smul t x _ hx =>
    rw [Algebra.smul_def,Subring.coe_mul,e]
    simpa only [zero_add] using (constant (c t.property)).mul hx

#print axioms box_height
end
end SigmaEcho
