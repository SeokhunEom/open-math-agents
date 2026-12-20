import SigmaProbesMatrix

/-! Step equations are linear conditions on cubic monomials after homogenization. -/

namespace SigmaProbes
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
open SigmaWidePath (Tables suffix)
open SigmaRecurrence (atStep Follows companion block)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure)
open SigmaCorrespondence (Linear)
open SigmaTrack3 (Track)
open SigmaTripleStep (Cap)
open SigmaGenericPair (pair)
variable {d e m n j k : ℕ} {M p b q a r : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v w : ℤ}
variable {x y : U u} {t : Track u N}
open SigmaPackBox (Low Fit width controlled)
variable {B K : ℕ → ℕ} {I J : Type} {Z : I → U u}

variable [Fintype I]

variable {L : Type} [CommRing L]

abbrev Cube (I : Type) := I × I × I

def tensor (x y z : I → L) (j : Cube I) := x j.1 * y j.2.1 * z j.2.2

def equation (o a q b r : I → L) :=
  tensor b r r + tensor o o o - (tensor (a+o) q q + tensor (a+o) q o + tensor (a+o) o o)

lemma product (x y z w : I → L) :
    form (tensor x y z) (tensor w w w) = form x w * form y w * form z w := by
  simp only [form,tensor,Fintype.sum_prod_type]
  rw [sum_mul,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc (x i*w i),sum_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intros
  ring

lemma form_add (x y z : I → L) :
    form (x+y) z=form x z + form y z := by
  simp only [form,Pi.add_apply,add_mul,sum_add_distrib]

lemma form_sub (x y z : I → L) :
    form (x-y) z=form x z - form y z := by
  simp only [form,Pi.sub_apply,sub_mul,sum_sub_distrib]

lemma check (o a q b r : I → U u) (e : form o Z=1) :
    form (equation o a q b r) (tensor Z Z Z)=0 ↔
      SigmaCorrespondence.Step (form a Z) (form q Z) (form b Z) (form r Z) := by
  simp only [equation,form_sub,form_add,product,e,sub_eq_zero,SigmaCorrespondence.Step,
    SigmaCorrespondence.phi]
  ring_nf

#print axioms product
#print axioms form_add
#print axioms form_sub
#print axioms check
end
end SigmaProbes
