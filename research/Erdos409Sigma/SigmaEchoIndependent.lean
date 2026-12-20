import SigmaEchoBox

/-! The coefficient field cannot support a polynomial relation on an element outside the negligible-height field. -/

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

open Polynomial in
lemma independent [Algebra F K] (l : Tendsto M u atTop) (c : F≤ Base l)
    (e : ∀ t : F,(algebraMap F K t).val=t.val)
    {x : K} (n : x.val∉Base l) : LinearIndependent F (fun i : ℕ => x^i) := by
  have t : Transcendental F x := by
    rintro ⟨p,hp,b⟩
    apply n
    apply little_closed (rate_top l) (K.subtype.comp (algebraMap F K)) _ p hp
    · rw [←Polynomial.map_map,show x.val=K.subtype x from rfl,eval_map_apply,
        eval_map_algebraMap,b,map_zero]
    · intro w
      change (algebraMap F K w).val∈Base l
      rw [e]
      exact c w.property
  have h := (basisMonomials F).linearIndependent.map' (aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp t))
  simpa only [coe_basisMonomials,monomial_one_right_eq_X_pow,Function.comp_def,
    AlgHom.toLinearMap_apply,map_pow,aeval_X] using h

#print axioms independent
end
end SigmaEcho
