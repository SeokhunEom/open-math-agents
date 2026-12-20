import SigmaStackAlternative

/-! Transfer all four controls and the alternative equation on the same sample. -/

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
variable {B K A Q : ℕ → ℕ}
open SigmaTripleStep (Cap)
open SigmaTables (Broad input)
variable {R D Z C : ℕ → ℕ} {V : Bool → U u}
variable {T : SigmaTrack3.Track u N}

variable (p : Stack u v)
include p

lemma Stack.transfer (m : ∀ j,Test (a j) (q j) B (width (j+1) N) (f j) (g j) (h j)) :
    Test (gather a) (gather q) (size B) (scale N) (p.hom f) (p.hom g) (p.hom h) := by
  have d := fun j => (m j).nz
  refine ⟨p.nz d,p.equation d (fun j => (m j).eq),?_,?_,p.fit (fun j => (m j).first),
    p.fit (fun j => (m j).second)⟩
  · let A j := variableAt u (a j)
    have t : Fit v (size B) (scale N) (p.hom (A*(h⁻¹)^2)) :=
      p.fit fun j => by simpa only [Pi.mul_apply,A,Pi.pow_apply,Pi.inv_apply,←inv_pow,div_eq_mul_inv]
        using (m j).left
    simpa only [A,map_mul,map_pow,p.inv d,p.nat,←inv_pow,div_eq_mul_inv] using t
  let Q j := variableAt u (q j)
  have t : Fit v (size B) (scale N) (p.hom (h*Q)) := p.fit fun j => (m j).right
  simpa only [Q,map_mul,p.nat] using t

lemma Stack.not_one (d : ∀ j,h j≠1) : p.hom h≠1 := by
  rw [←map_one p.hom]
  exact p.different (g:=1) d

#print axioms Stack.transfer
#print axioms Stack.not_one
end
end SigmaStack
