import SigmaBothPlacesRational
import SigmaBothPlacesAvoid

/-! Both primes over the zero state are needed to exclude a quadratic extension. -/

namespace SigmaBothPlaces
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
open SigmaPlace
open Polynomial
open SigmaLogarithm (tangentAt)
open SigmaJacobianPlane (coord eval_coord)
open SigmaDouble
variable {F : IntermediateField (constants l) (U u)} {h₀ h₁ h₂ : Polynomial F}

theorem no_quadratic (f : Window a q r b P Q) (d : ∀ᶠ i in u,(r i).Coprime (b i))
    (p : w∈Surface l (pair u a q)) (j : y∈Surface l (pair u a q)) :
    w + variableAt u r * y + variableAt u r^2 ≠ 0 := by
  have h : invertible u b (variableAt u r) :=
    ⟨prime_nz f.prime,nat_place u b r,
     nat_inverse (d.mono fun _ t => t.symm) (f.prime.mono fun _ t => t.pos)⟩
  let G := adjoin (axis l q) {variableAt u b*variableAt u r^2}
  have u₀ : variableAt u q∈G :=
    G.algebraMap_mem ⟨_,subset_adjoin (constants l) _ (Set.mem_singleton _)⟩
  have v₀ : variableAt u b*variableAt u r^2∈G := subset_adjoin _ _ (Set.mem_singleton _)
  have e : variableAt u a + 1 =
      (variableAt u b*variableAt u r^2+1) / variableAt u (SigmaThreeMin.phi ∘ q) := by
    have n : variableAt u (SigmaThreeMin.phi ∘ q) ≠ 0 :=
      mk_ne_zero.mpr (.of_forall fun _ => Nat.cast_ne_zero.mpr (by simp [SigmaThreeMin.phi]))
    rw [eq_div_iff n,SigmaTwoPartials.phi_lift]
    exact (SigmaBracketBound.step f.step).symm
  rw [SigmaTwoPartials.phi_lift] at e
  have t : variableAt u a ∈ G := by
    rw [eq_sub_of_add_eq e]
    exact sub_mem (div_mem (add_mem v₀ (one_mem G))
      (add_mem (add_mem (pow_mem u₀ _) u₀) (one_mem G))) (one_mem G)
  exact exclude (F:=axis l q) f.prime (prime f) (fun _ => f.line) (fun _ => line f) h rfl
    (extend_axis G t p) (extend_axis G t j)

#print axioms no_quadratic
end
end SigmaBothPlaces
