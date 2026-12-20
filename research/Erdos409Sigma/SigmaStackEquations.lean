import SigmaStackWidths

/-! The step equation and arithmetic restrictions pass to varying offsets. -/

namespace SigmaStack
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
open SigmaLinear hiding rational
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
open SigmaGenericPair (pair)
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaThreeMin (Step)
open SigmaBorder (High Scale Order)
open SigmaShortRank (pool)
variable {I J : Type} {d k m n : ℕ} {f g h : ℕ → U u} {r : ℕ → ℕ → ℚ}
variable {a q b c z w : ℕ → ℕ → ℕ}
variable {x y t : U u} {W : Submodule (constants l) (U u)}
variable (p : Stack u v)
include p

lemma Stack.stepped
    (s : ∀ j,∀ᶠ i in u,Step (N i) (q j i) (a j i) (z j i) (b j i)) :
    ∀ᶠ i in v,Step (size N i) (gather q i) (gather a i) (gather z i) (gather b i) :=
  p _ (.of_forall fun j => by simpa only [size,gather_pair] using s j)

lemma Stack.many
    (s : ∀ j,SigmaTables.Broad u N (SigmaTables.input (a j) (q j))) :
    SigmaTables.Broad v (size N) (SigmaTables.input (gather a) (gather q)) := by
  intro k V h
  apply p
  refine .of_forall fun j => ?_
  have e (i : ℕ) : SigmaTables.input (gather a) (gather q) (Nat.pair j i)=SigmaTables.input (a j) (q j) i := by
    funext k
    simp only [SigmaTables.input,gather_pair]
  simpa only [e,size,gather_pair] using s j k V h

lemma Stack.cap
    (s : ∀ j,SigmaTripleStep.Cap u N (a j) (q j)) :
    SigmaTripleStep.Cap v (size N) (gather a) (gather q) := by
  intro ε e
  apply p
  exact .of_forall fun j => by simpa only [rate,size,gather_pair] using s j ε e

lemma Stack.equation (n : ∀ j,h j≠0)
    (w : ∀ j,SigmaCorrespondence.Step (variableAt u (a j)/h j^2)
      (h j*variableAt u (q j)) (f j) (g j)) :
    SigmaCorrespondence.Step (variableAt v (gather a)/(p.hom h)^2)
      (p.hom h*variableAt v (gather q)) (p.hom f) (p.hom g) := by
  let A j := variableAt u (a j)
  let Q j := variableAt u (q j)
  have e : f*g^2+1=(A*(h⁻¹)^2+1)*((h*Q)^2+h*Q+1) := by
    funext j
    simpa only [SigmaCorrespondence.Step,SigmaCorrespondence.phi,Pi.add_apply,Pi.mul_apply,
      Pi.pow_apply,Pi.inv_apply,Pi.one_apply,←inv_pow,div_eq_mul_inv,A,Q] using w j
  simpa only [SigmaCorrespondence.Step,SigmaCorrespondence.phi,A,Q,map_add,map_mul,map_pow,
    map_one,p.inv n,p.nat,←inv_pow,div_eq_mul_inv] using congrArg p.hom e

#print axioms Stack.stepped
#print axioms Stack.many
#print axioms Stack.cap
#print axioms Stack.equation
end
end SigmaStack
