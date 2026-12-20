import SigmaHarborZero

/-! There are summably bounded substitutes for all coordinates outside a finite exceptional set. -/

namespace SigmaHarbor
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
open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaReef (Credit Full Extra Triples Single Double)
open IntermediateField hiding normal
open SigmaLookup (rate rate_top Base)
open SigmaQuota (line Earns enters)
open SigmaPlace (prime_nz)
variable {u : Ultrafilter ℕ} {M x q r a c y b : ℕ → ℕ}
variable {w n k : ℕ} {E : IntermediateField ℚ (U u)} {l : Tendsto M u atTop}
variable {D : Derivation ℚ (U u) (U u)} {ε : ℝ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {z v : U u}
open SigmaCargo (Pair normal normal_swap one)
open SigmaQuota (Cells)
open SigmaContact (G output)
open SigmaQuota (Uniform Row NewAxis)
open SigmaSequence (Fuel desk stage)
variable {I : Type} [LinearOrder I] [WellFoundedLT I]
variable {f : I → U u} {p : I → ℝ}
variable {C B : ℝ} {S : Set (U u)}
open SigmaLookup (Short lookup)
open SigmaTri (cl)
variable {L : ℕ → ℕ} {T : Set (U u)} {m : ℕ} {d : I → U u} {h : I → ℝ}

lemma Path.small (a : Path l C S f p) (q : 0≤ C) (g : Fuel l S B) :
    ∃ (s : Set I) (d : I → U u),s.Finite ∧
      (∀ i,i∉s → f i∈line (desk S f i) (d i)) ∧
      (∀ i,∀ᶠ j in u,height ((d i).rep j)≤(C*p i)*rate M j) := by
  have t := a.sum g
  let s := {i | p i=0} ∪ {i | 1≤ p i}
  have b (i : I) : ∃ z : U u,(i∉s → f i∈line (desk S f i) z) ∧
      ∀ᶠ j in u,height (z.rep j)≤(C*p i)*rate M j := by
    by_cases y : i∈s
    · refine ⟨0,fun k => (k y).elim,?_⟩
      filter_upwards [eventually_rep_mk u (0:ℕ → ℚ)] with j w
      rw [map_zero,Pi.zero_apply] at w
      rw [w,height_zero]
      exact mul_nonneg (mul_nonneg q (a.nonneg i)) (Real.log_natCast_nonneg _)
    have b : 0< p i := (a.nonneg i).lt_of_ne fun k => y (.inl k.symm)
    have c : p i<1 := lt_of_not_ge fun k => y (.inr k)
    obtain ⟨z,_,j,k⟩ := (a i).store b c
    exact ⟨z,fun _ => j,k.mono fun _ v => by rwa [mul_assoc]⟩
  choose d w e using b
  exact ⟨s,d,(a.zeros t).union (high_finite t),w,e⟩

#print axioms Path.small
end
end SigmaHarbor
