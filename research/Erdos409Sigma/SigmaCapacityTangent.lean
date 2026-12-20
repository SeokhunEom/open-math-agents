import SigmaCapacityWindow

/-! The incoming base is a uniformizer and the preceding coordinate has unit tangent. -/

namespace SigmaCapacity
open SigmaPlace hiding Window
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

lemma Window.unit : tangent r P Q (variableAt u q) ≠ 0 ∧
    (tangent r P Q (variableAt u q))⁻¹ ∈ place u r := by
  have g := f.test
  refine ⟨by intro e;rw [e,zero_div] at g;exact g (zero_mem _),?_⟩
  by_contra h
  apply g (fall_mem f.prime h ?_)
  rw [tangent_apply]
  exact f.clear f.next (source_mem l a q false) (nat_mem l r) (nat_mem l q)

lemma Window.fresh : ¬Small u N plain r := by
  intro k
  have h := SigmaTables.read_base f.step l k
  have e : P (variableAt u r)=0 := P.map_algebraMap ⟨_,h⟩
  have d : Q (variableAt u r)=0 := Q.map_algebraMap ⟨_,h⟩
  apply f.unit.1
  rw [tangent_apply,jac,e,d,zero_mul,zero_mul,sub_zero,mul_zero]

lemma Window.ring (h : x∈ringAt l) : x∈place u r := table_mem f.prime f.fresh h

lemma Window.constant (h : x∈constants l) : x∈place u r :=
  f.ring (SigmaTables.fixed h)

lemma Window.constant_inv (h : x∈constants l) : x⁻¹∈place u r :=
  f.constant (inv_mem h)

lemma Window.tangent_integral (s : x∈belongs l a q) (t : x∈regular l) :
    tangent r P Q x∈place u r := by
  rw [tangent,SigmaJacobianPlane.eval_coord]
  exact f.clear f.next s (nat_mem l r) t

#print axioms Window.identity
#print axioms Window.test
#print axioms Window.unit
#print axioms Window.fresh
#print axioms Window.ring
#print axioms Window.tangent_integral
end
end SigmaCapacity
