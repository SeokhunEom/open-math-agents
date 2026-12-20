import SigmaMinorCost

/-! Coordinate scaling by an exponent that varies with the sample. -/

namespace SigmaShift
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
open SigmaProbes (sample lift lift_sample form_lift)
open SigmaCoarse
variable {q b₀ d : ℕ} {X Y : I → A p l} {e f g : I → U u} {r t : ℕ → ℕ}

def sh (u : Ultrafilter ℕ) (p : ℕ) (j : ℕ → ℕ) := liftQ u (fun i => (p:ℚ)^j i)

lemma sh_ne (u : Ultrafilter ℕ) (p : ℕ) [Fact p.Prime] (j : ℕ → ℕ) : sh u p j≠0 :=
  mk_ne_zero.mpr (.of_forall fun i => (positive p (j i)).ne')

omit [Fact p.Prime] in
lemma add (u : Ultrafilter ℕ) (p : ℕ) (j k : ℕ → ℕ) :
    sh u p (j+k)=sh u p j*sh u p k := by
  unfold sh
  rw [←map_mul]
  simp only [Pi.add_apply,pow_add]
  rfl

omit [Fact p.Prime] in
lemma tables (l : Tendsto N u atTop) (p : ℕ) (v : Dash u N j) : sh u p j∈Tables l :=
  read_mk.mpr ((v.small l).map fun d => (p:ℚ)^d)

lemma bounded (l : Tendsto N u atTop) (p : ℕ) [Fact p.Prime] (j : ℕ → ℕ) :
    sh u p j∈A p l := by
  rw [sh,mkA]
  apply cheap l
  exact .of_forall fun i => by simpa only [Nat.cast_pow] using padicNorm.of_nat (p:=p) (p^j i)

lemma paid (l : Tendsto N u atTop) (v : Light p u N j) : (sh u p j)⁻¹ ∈ A p l := by
  rw [sh,←mk_inv,mkA]
  exact ⟨j,v,.of_forall fun i => by rw [Pi.inv_apply,SigmaCoarse.norm_inv,power,inv_inv]⟩

lemma ratio (l : Tendsto N u atTop) (p : ℕ) [Fact p.Prime] (j k : ℕ → ℕ) :
    sh u p (j-k)*(sh u p k / sh u p j)∈A p l := by
  rw [←mul_div_assoc,←add,show (j-k)+k=(k-j)+j by ext;simp;omega,add,
    mul_div_cancel_right₀ _ (sh_ne u p j)]
  exact bounded l p _

#print axioms sh_ne
#print axioms add
#print axioms tables
#print axioms bounded
#print axioms paid
#print axioms ratio
end
end SigmaShift
