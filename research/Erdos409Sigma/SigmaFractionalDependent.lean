import SigmaFractionalHeight

/-! The normalized integer and complementary fraction are algebraically dependent at any margin below one half. -/

namespace SigmaFractional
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
open SigmaBand (margin)
variable {X Y D H : U u}
open SigmaJoint (rel scalar)
open SigmaCorrespondence (phi)
open SigmaTableFactor (signed constant)
variable {Y₀ : ℕ → ℕ}
open SigmaAlternate (integer SmallInt)
variable {a₀ b₀ : ℚ} {Y₁ : ℕ → ℕ}

lemma dependent (f : Window a q r b P Q) (g : x∈belongs l a q) (h : y∈belongs l a q)
    (e : x∉constants l) (d : 2*δ<1)
    (m : x=variableAt u M) (n : y=variableAt u T/variableAt u Y₀)
    (j : ∀ᶠ i in u,0 < M i ∧ log (M i*Y₀ i:ℕ) ≤ δ*rate N i)
    (i : ∀ᶠ i in u,0 < T i ∧ log (T i) ≤ δ*rate N i)
    (s : ∀ᶠ i in u,0 < Y₀ i) :
    IsAlgebraic (adjoin (constants l) {x}) y := by
  have a : ∀ᶠ i in u,den (x.rep i) ≤ rate N i ∧ den (y.rep i) ≤ rate N i ∧
      2*(den (x.rep i)+den (y.rep i))+log (x.rep i:ℝ)+log (y.rep i:ℝ) ≤ 2*δ*rate N i := by
    rw [m,n,variableAt,variableAt,variableAt,←show liftQ u
      ((fun i => (T i:ℚ))/(fun i => (Y₀ i:ℚ)))=liftQ u (fun i => (T i:ℚ))/liftQ u
        (fun i => (Y₀ i:ℚ)) from mk_div _ _]
    filter_upwards [j,i,s,(rate_top l).eventually (eventually_gt_atTop 0),
      eventually_rep_mk u (fun i => (M i:ℚ)),
      eventually_rep_mk u ((fun i => (T i:ℚ))/(fun i => (Y₀ i:ℚ)))] with i x t w p z k
    rw [z,k,Pi.div_apply]
    exact price_data p d x.1 t.1 w x.2 t.2
  apply SigmaBand.dependent f g h e
  by_contra b
  have k := SigmaSharp.basic f.step f.many f.free f.basis (mem_acl.mp g) (mem_acl.mp h)
    (a.mono fun _ t => t.1) (a.mono fun _ t => t.2.1) rfl b ((1-2*δ)/2) (by linarith only [d])
  let w := jac P Q (variableAt u r) x y
  obtain ⟨t,v,s,p,r₁⟩ := (k.and (a.and (((rate_top l).eventually
    (eventually_gt_atTop 0)).and (mk_ne_zero.mp
      (show liftQ u w.rep≠0 by rw [mk_rep];exact b))))).exists
  exact price_zero p d s.2.2 v r₁

#print axioms dependent
end
end SigmaFractional
