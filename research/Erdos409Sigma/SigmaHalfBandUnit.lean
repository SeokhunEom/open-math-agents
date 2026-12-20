import SigmaRelativeAreaDependence
import SigmaHalfBandBracket

/-! In the integer case the incoming tangent detects all nonconstant elements below one half. -/

namespace SigmaHalfBand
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
open SigmaBand (dependent local_unit regular_Q precise)
open SigmaAlternate (SmallInt)
variable {β : ℝ}

lemma outgoing (f : Window a q r b P Q) (m : margin u N η a q r) (k₀ : η < δ)
    (c : cap u N a) (i : x∈belongs l a q) (d : 2*δ<1) (h : SmallInt u N δ x)
    (g : IsAlgebraic (adjoin (constants l) {variableAt u q}) x) : x∈constants l := by
  have k : P x=0 := by
    apply deriv_zero_of_isAlgebraic_adjoin g
    intro y v
    rw [Set.mem_singleton_iff.mp v]
    exact f.basis.2.1
  apply zero_partials f.basis (mem_acl.mp i) k
  by_contra z
  have j : variableAt u r*Q x=jac P Q (variableAt u r) (variableAt u a) x := by
    rw [jac,show P (variableAt u a)=1 from f.basis.1,
      show Q (variableAt u a)=0 from f.basis.2.2.1,one_mul,zero_mul,sub_zero]
  have n := mul_ne_zero (prime_nz f.prime) z
  have t := (local_unit f (bracket f m k₀ i d h (source_mem l a q true) c j n)).2
  apply no_inverse f.prime
  simpa only [mul_inv,mul_assoc,inv_mul_cancel₀ z,mul_one] using mul_mem t (regular_Q f g)

lemma incoming (f : Window a q r b P Q) (m : margin u N η a q r) (k₀ : η < δ) (cr : cap u N r)
    (g : Window b r z c P₁ Q₁) (o : margin u N η b r z) (cb : cap u N b)
    (i : x∈belongs l a q) (j : x∈belongs l b r) (d : 2*δ<1) (h : SmallInt u N δ x)
    (e : x∉constants l) :
    tangent r P Q x≠0 ∧ (tangent r P Q x)⁻¹∈place u r := by
  have k : variableAt u r∉constants l := by
    intro b
    exact no_inverse f.prime (f.constant_inv b)
  have t : tangent r P Q x=jac P Q (variableAt u r) (variableAt u r) x := by
    rw [tangent,SigmaJacobianPlane.eval_coord];rfl
  have n : tangent r P Q x≠0 := by
    intro a
    exact e (outgoing g o k₀ cb j d h (dependent f f.next i k (t.symm.trans a)))
  exact ⟨n,(local_unit f (bracket f m k₀ i d h f.next cr t n)).2⟩

theorem integral (f : Window a q r b P Q) (m : margin u N η a q r) (k₀ : η < δ) (cr : cap u N r)
    (g : Window b r z c P₁ Q₁) (o : margin u N η b r z) (cb : cap u N b)
    (v : variableAt u r∈bounded l) (s : x∈fractions l a q)
    (i : x∈belongs l a q) (j : x∈belongs l b r) (d : 2*δ<1) (h : SmallInt u N δ x)
    (e : x∉constants l) (k : IsAlgebraic (adjoin (constants l) {x}) y) :
    y∈place u r := by
  obtain ⟨u₀,b₀⟩ := incoming f m k₀ cr g o cb i j d h e
  have t : ∀ᶠ i in u,height (x.rep i)<rate N i := by
    obtain ⟨M,rfl,h₁⟩ := h
    filter_upwards [h₁,(rate_top l).eventually (eventually_gt_atTop 0),
      eventually_rep_mk u (fun i => (M i:ℚ))] with a h p t
    rw [variableAt,t,log_nat h.1.ne']
    linarith only [h.2,p,mul_pos (sub_pos.mpr d) p]
  exact SigmaLocalization.integral f v s (local_unit f t).1 u₀ b₀ k

#print axioms outgoing
#print axioms incoming
#print axioms integral
end
end SigmaHalfBand
