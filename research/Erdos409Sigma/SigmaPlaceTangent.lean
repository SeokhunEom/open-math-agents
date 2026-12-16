import SigmaPlaceWindow

/-! Differentiating the transition exhibits a transverse direction at the next prime. -/

namespace SigmaPlace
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
variable (f : Window a q r b P Q)
include f

abbrev tangent (r : ℕ → ℕ) (P Q : Partial l) :=
  SigmaJacobianPlane.coord (variableAt u r) P Q (variableAt u r)

omit f in
lemma tangent_apply : tangent r P Q (variableAt u q) =
    jac P Q (variableAt u r) (variableAt u r) (variableAt u q) := by
  rw [tangent,SigmaJacobianPlane.eval_coord]
  rfl

lemma Window.identity :
    variableAt u r * jac P Q (variableAt u r) (variableAt u b) (variableAt u q)
    + 2 * variableAt u b * tangent r P Q (variableAt u q) =
      variableAt u (SigmaThreeMin.phi ∘ q) := by
  have ha : P (variableAt u a)=1 := f.basis.1
  have hq : P (variableAt u q)=0 := f.basis.2.1
  have vq : Q (variableAt u q)=1 := f.basis.2.2.2
  have w := congrArg P (SigmaBracketBound.step f.step)
  simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero,ha,hq,
    add_zero,zero_add,mul_zero,mul_one] at w
  rw [SigmaTwoPartials.phi_lift,tangent_apply,jac,jac,hq,vq]
  linear_combination w

lemma Window.test : tangent r P Q (variableAt u q)/variableAt u r ∉ place u r := by
  intro s
  have y : variableAt u q ∈ belongs l a q := source_mem l a q false
  have j := f.clear f.output y (nat_mem l b) (nat_mem l q)
  have h : (variableAt u (SigmaThreeMin.phi ∘ q))⁻¹∈place u r :=
    nat_inverse (f.step.mono fun _ t => t.unit_b.2.symm)
      (.of_forall fun _ => by simp [SigmaThreeMin.phi])
  apply no_inverse f.prime
  have n := prime_nz f.prime
  have hn : variableAt u (SigmaThreeMin.phi ∘ q) ≠ 0 :=
    mk_ne_zero.mpr (.of_forall fun _ => Nat.cast_ne_zero.mpr (by simp [SigmaThreeMin.phi]))
  convert mul_mem (add_mem j (mul_mem (mul_mem (show (2:U u)∈place u r by
    simp) (nat_place _ _ b)) s)) h using 1
  rw [←div_eq_mul_inv,eq_div_iff hn,←f.identity]
  field_simp

#print axioms Window.identity
#print axioms Window.test
end
end SigmaPlace
