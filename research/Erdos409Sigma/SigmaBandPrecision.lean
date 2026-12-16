import SigmaBandSegment
import SigmaBandAreas

/-! Exact denominator cancellation and adjustable slack for integer Jacobians. -/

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

lemma Segment.no_loss (e : Segment a q r b z c P Q) :
    ∀ᶠ i in u,((factor P Q r b z).rep i).den=((area P Q r b r).rep i).den := by
  filter_upwards [e.represent,e.step',den_small e.toWindow e.c_mem e.next,
    den_small e.toWindow e.next' e.next] with i x t y w
  exact cancel x.1 x.2 t.dst.qp t.unit_b.2.symm (y.trans t.dst.lq) (w.trans t.dst.lq)

def margin (u : Ultrafilter ℕ) (N : ℕ → ℕ) (η : ℝ) (a q r : ℕ → ℕ) :=
  ∀ᶠ i in u,rate a i+rate q i-rate r i-rate N i ≤ η*rate N i

lemma precise (f : Window a q r b P Q)
    (k : η<δ) (s₀ : margin u N η a q r)
    (x : variableAt u M∈belongs l a q) (y : variableAt u T∈belongs l a q)
    (nz : area P Q r M T ≠ 0) :
    ∀ᶠ i in u,log ((area P Q r M T).rep i).den ≤ δ*rate N i ∧
      log ((area P Q r M T).rep i).num.natAbs + rate N i ≤ rate M i+rate T i+(δ-η)*rate N i := by
  obtain ⟨d,s⟩ := components f.step f.many f.free f.basis (mem_acl.mp x) (mem_acl.mp y)
    (nat_mem l M) (nat_mem l T) rfl nz
  filter_upwards [d (δ-η) (sub_pos.mpr k),s (δ-η) (sub_pos.mpr k),s₀,
    (rate_top l).eventually (eventually_gt_atTop 0),eventually_rep_mk u (fun i => (M i:ℚ)),
    eventually_rep_mk u (fun i => (T i:ℚ))] with i a b c p t w
  change (variableAt u M).rep i=(M i:ℚ) at t
  change (variableAt u T).rep i=(T i:ℚ) at w
  rw [t,w,Rat.cast_natCast,Rat.cast_natCast] at b
  change log ((area P Q r M T).rep i).num.natAbs+rate N i-rate M i-rate T i ≤ _ at b
  constructor
  · linarith only [a,c]
  linarith only [b]

#print axioms Segment.no_loss
#print axioms precise
end
end SigmaBand
