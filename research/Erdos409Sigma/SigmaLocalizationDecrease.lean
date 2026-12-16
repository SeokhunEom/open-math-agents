import SigmaLocalizationDrop

/-! Repeated division of a nonunit numerator cannot continue indefinitely. -/

namespace SigmaLocalization
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (listed ringAt allowed)
variable {a q b r z c p N₁ : ℕ → ℕ} {x y t w : U u} {m d : ℕ}
open SigmaPlace (Window place mem_place prime_nz clear_mk)
open SigmaSharp (belongs)
open SigmaTables (Partial)
open Polynomial
variable {P Q : Partial l} {s : U u} {F : IntermediateField (constants l) (U u)}

lemma savings (f : Window a q r b P Q) (n : x≠0) (h : x⁻¹∉place u r) :
    ∀ᶠ i in u,0 ≤ log ((x/variableAt u r).rep i).num.natAbs ∧
      log ((x/variableAt u r).rep i).num.natAbs ≤ log (x.rep i).num.natAbs-rate N i := by
  let y := x/variableAt u r
  have g : variableAt u r * y=x := mul_div_cancel₀ _ (prime_nz f.prime)
  have z : y≠0 := div_ne_zero n (prime_nz f.prime)
  rw [←mk_rep y,←mk_rep x,variableAt,←map_mul] at g
  have e := mk_eq_mk.mp g
  filter_upwards [e,SigmaPlace.fall f.prime h,f.step,
      mk_ne_zero.mp (show liftQ u x.rep≠0 by rwa [mk_rep]),
      mk_ne_zero.mp (show liftQ u y.rep≠0 by rwa [mk_rep])] with i t v w k p
  have g : 1 ≤ (y.rep i).num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr p)
  refine ⟨Real.log_nonneg (by exact_mod_cast g),?_⟩
  exact (drop (X:=x.rep i) (Y:=y.rep i) (p:=r i) t v w.dst.qp.pos k).trans
    (by exact sub_le_sub le_rfl (log_le_nat w.src.scale w.dst.lq.le))

lemma lighter (f : Window a q r b P Q) (n : x≠0) (h : x⁻¹∉place u r)
    (w : weight u N x m) : 0 < m ∧ weight u N (x/variableAt u r) (m-1) := by
  have e := savings f n h
  have a : 0 < m := by
    obtain ⟨i,⟨b,c⟩,d,g⟩ := (e.and (w.and ((rate_top l).eventually (eventually_gt_atTop 0)))).exists
    by_contra! t
    rw [Nat.eq_zero_of_le_zero t,Nat.cast_zero,zero_mul] at d
    linarith only [b,c,d,g]
  refine ⟨a,?_⟩
  filter_upwards [e,w] with i v t
  rw [Nat.cast_sub a,Nat.cast_one,sub_mul,one_mul]
  exact v.2.trans (sub_le_sub t le_rfl)

#print axioms savings
#print axioms lighter
end
end SigmaLocalization
