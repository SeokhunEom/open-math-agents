import SigmaEchoValuation
import SigmaEchoIndependent

/-! The strict gap between the degree cost and the valuation cost rules out 217 factors. -/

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

lemma Short.exclude (p : ∀ᶠ i in u,(y i).Prime) (b : ∀ᶠ i in u,M i≤ y i)
    (n : x≠0) (h : Short l (216*(1001/1000)) x) : x/N u y^217∉place u y := by
  intro t
  have a := price p n 217 t
  have d := h.height (1/2) (by norm_num)
  obtain ⟨i,e,g,hp,k,v,w⟩ := (a.and (d.and (b.and ((l.eventually (eventually_gt_atTop 0)).and
    (((rate_top l).eventually (eventually_gt_atTop 0)).and
      (mk_ne_zero.mp (show liftQ u x.rep≠0 by rwa [mk_rep]))))))).exists
  have j : rate M i≤ rate y i :=
    Real.log_le_log (by exact_mod_cast k) (by exact_mod_cast hp)
  have f : log (x.rep i).num.natAbs ≤ OAI.NumberTheory.Transcendence.Arith.height (x.rep i) := by
    rw [SigmaLookup.height_log]
    exact Real.log_le_log (by exact_mod_cast Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr w))
      (by exact_mod_cast le_max_left ..)
  norm_num only [Nat.cast_ofNat] at e
  linarith only [e,g,v,j,f]

#print axioms Short.exclude
end
end SigmaEcho
