import SigmaBandIncoming

/-! Denominators of coordinate Jacobians are smaller than the next base. -/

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
open SigmaSharp (factor area derivatives output components cancel divide_num)
open SigmaThreeMin (Step)
variable {M T : ℕ → ℕ}
variable {G : IntermediateField (constants l) (U u)}

lemma estimates (f : Window a q r b P Q)
    (x : variableAt u M∈belongs l a q) (y : variableAt u T∈belongs l a q)
    (nz : area P Q r M T ≠ 0) :
    ∀ᶠ i in u,log ((area P Q r M T).rep i).den ≤ 3*rate N i/4 ∧
      log ((area P Q r M T).rep i).num.natAbs + rate N i ≤ rate M i+rate T i+rate N i/100 := by
  obtain ⟨d,s⟩ := components f.step f.many f.free f.basis (mem_acl.mp x) (mem_acl.mp y)
    (nat_mem l M) (nat_mem l T) rfl nz
  filter_upwards [d (1/100) (by norm_num),s (1/100) (by norm_num),f.room,
    (rate_top l).eventually (eventually_gt_atTop 0),eventually_rep_mk u (fun i => (M i:ℚ)),
    eventually_rep_mk u (fun i => (T i:ℚ))] with i a b c p t w
  change (variableAt u M).rep i=(M i:ℚ) at t
  change (variableAt u T).rep i=(T i:ℚ) at w
  rw [t,w,Rat.cast_natCast,Rat.cast_natCast] at b
  change log ((area P Q r M T).rep i).num.natAbs+rate N i-rate M i-rate T i ≤ _ at b
  constructor
  · linarith only [a,c,p]
  linarith only [b]

lemma den_small (f : Window a q r b P Q)
    (x : variableAt u M∈belongs l a q) (y : variableAt u T∈belongs l a q) :
    ∀ᶠ i in u,((area P Q r M T).rep i).den < N i := by
  by_cases e : area P Q r M T=0
  · filter_upwards [mk_eq_zero.mp (show liftQ u (area P Q r M T).rep=0 by rwa [mk_rep]),
      l.eventually (eventually_gt_atTop 1)] with i hi p
    rwa [hi,Rat.den_zero]
  filter_upwards [estimates f x y e,(rate_top l).eventually (eventually_gt_atTop 0),l.eventually (eventually_gt_atTop 0)] with i h p pn
  by_contra! w
  exact (show log ((area P Q r M T).rep i).den < rate N i by linarith only [h.1,p]).not_ge
    (log_le_nat pn w)

#print axioms estimates
#print axioms den_small
end
end SigmaBand
