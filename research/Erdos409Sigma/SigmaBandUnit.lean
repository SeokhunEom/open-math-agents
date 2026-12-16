import SigmaBandDependent

/-! Rational functions of sufficiently small height are regular with regular inverse at the next base. -/

namespace SigmaBand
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
open SigmaPlace (tangent fall_table no_inverse fall_mem)
open SigmaTables (bounded)
open SigmaTables (jac)
open SigmaSharp (source_mem zero_partials coordinates den_le_height log_abs num_nonneg price)
open SigmaGenericPair (pair)
open SigmaLocalization (fractions)
open ArithmeticJacobian SigmaSum
open SigmaExcess (split_height den_eq)
variable {δ η : ℝ} {P₁ Q₁ : Partial l}

lemma local_unit (f : Window a q r b P Q)
    (h : ∀ᶠ i in u,height (x.rep i)<rate N i) :
    x∈place u r ∧ x⁻¹∈place u r := by
  by_cases t : x=0
  · rw [t,inv_zero];exact ⟨zero_mem _,zero_mem _⟩
  have v : x⁻¹∈place u r ↔ ∀ᶠ i in u,(r i).Coprime ((x.rep i)⁻¹).den := by
    rw [←mk_rep x,←mk_inv,mk_rep]
    exact clear_mk _ _
  rw [v,mem_place,←eventually_and]
  filter_upwards [h,f.step,mk_ne_zero.mp (show liftQ u x.rep≠0 by rwa [mk_rep])] with i b p k
  have v := p.dst.qp
  have m : max (x.rep i).num.natAbs (x.rep i).den < r i := by
    rw [height_log] at b
    exact lt_of_not_ge fun w => b.not_ge
      (log_le_nat p.src.scale (p.dst.lq.le.trans w))
  rw [max_lt_iff] at m
  change (r i).Coprime (x.rep i).den ∧ (r i).Coprime ((x.rep i)⁻¹).den
  rw [Rat.den_inv_of_ne_zero k]
  exact ⟨v.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Rat.den_pos _) m.2),
    v.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr k)) m.1)⟩

#print axioms local_unit
end
end SigmaBand
