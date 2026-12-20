import SigmaInclineMenu

/-! Specialize the finite menu at rational representatives, including vanishing slopes. -/

namespace SigmaIncline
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
open Finset IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaVolumeModel
open SigmaTri (cl prior)
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {a q r : ℕ} {s : ℚ}

variable {q r a : ℕ → ℕ}

lemma rate_lift (s : U u) (j : Mode) :
    ∀ᶠ n in u,rateAt (s.rep n) j=(rateAt s j).rep n := by
  apply mk_eq_iff.mp
  cases j with
  | base => exact map_one (liftQ u)
  | right => exact mk_rep _
  | top =>
    change liftQ u (-2*(1+s.rep))= -2*(1+s)
    simp only [map_mul,map_neg,map_ofNat,map_add,map_one,liftQ,mk_rep]

lemma test (s : U u) (j : Mode) :
    ∀ᶠ n in u,(rateAt (s.rep n) j=0 ↔ rateAt s j=0) := by
  by_cases h : rateAt s j=0
  · have t : ∀ᶠ n in u,(0:ℚ)=(rateAt s j).rep n := mk_eq_iff.mp (by
      change liftQ u 0=rateAt s j
      rw [map_zero,h])
    filter_upwards [rate_lift s j,t] with n e p
    exact iff_of_true (e.trans p.symm) h
  filter_upwards [rate_lift s j,away h] with n e p
  simp only [e,p,h]

lemma lift_options (s : U u) (q r a : ℕ → ℕ) (j : Mode) :
    ∀ᶠ n in u,(point (N u q) (N u r) (N u a) s j).rep n =
      point (q n:ℚ) (r n:ℚ) (a n:ℚ) (s.rep n) j ∧
      (ratio s j).rep n=ratio (s.rep n) j := by
  have e (x : ℕ → ℕ) : ∀ᶠ n in u,(x n:ℚ)=(N u x).rep n := mk_eq_iff.mp rfl
  have h : ∀ᶠ n in u,(1:ℚ)=(1:U u).rep n := mk_eq_iff.mp (map_one (liftQ u))
  filter_upwards [test s j,rate_lift s j,e q,e r,e a,h] with n t d v w g o
  unfold point ratio
  simp only [t]
  split
  · exact ⟨v.symm,o.symm⟩
  refine ⟨?_,d.symm⟩
  cases j
  · exact v.symm
  · exact w.symm
  exact g.symm

lemma earned (s : U u) (g : ∀ᶠ n in u,Split (q n) (r n) (a n)) :
    ∀ᶠ n in u,Admits (point (N u q) (N u r) (N u a) s) (ratio s) n (height (s.rep n)) := by
  filter_upwards [g,eventually_all.mpr (lift_options s q r a)] with n e t
  refine ⟨_,earn_mean (s.rep n),fun v => ?_⟩
  obtain ⟨i,w⟩ := local_price e (s.rep n) v
  exact ⟨i,by rw [(t i).1,(t i).2];exact w⟩

#print axioms rate_lift
#print axioms test
#print axioms lift_options
#print axioms earned
end
end SigmaIncline
