import SigmaBoxField

/-! Clear all denominators in an entire univariate equation at once. -/

namespace SigmaBox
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
open SigmaTables (Broad constants plain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {d k m n : ℕ} {z : Fin d → ℕ → ℕ} {r x y p : ℕ → ℕ} {f g : ℕ → Param d} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}

lemma clear (m : ∀ j,variableAt u (z j)∈small (rate_top l)) (P : Polynomial (BasisField l z)) :
    ∃ (Q : BoxPolynomial d) (g : ℕ → Param d),Full l z Q ∧ Entry l z g ∧ code u z g≠0 ∧
      Q.map (code u z)=C (code u z g)*P.map (algebraMap (BasisField l z) (U u)) := by
  induction P using Polynomial.induction_on' with
  | monomial j x =>
    obtain ⟨f,g,s,t,h,e⟩ := fractions m x.property
    refine ⟨C f*Polynomial.X^j,g,?_,t,h,?_⟩
    · intro i
      rw [coeff_C_mul_X_pow]
      split
      · exact s
      exact Entry.zero l z
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
        ←e,Polynomial.map_monomial,←C_mul_X_pow_eq_monomial,←mul_assoc,←map_mul]
    rw [mul_comm x.val]
    rfl
  | add P Q b c =>
    obtain ⟨B,g,r,t,h,y⟩ := b
    obtain ⟨A,f,s,p,k,z⟩ := c
    refine ⟨_,_,(r.scale p).add (s.scale t),t.mul p,
      by rw [map_mul];exact mul_ne_zero h k,?_⟩
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_C,y,z,Polynomial.map_add,map_mul,map_mul]
    ring

#print axioms clear
end
end SigmaBox
