import SigmaFoamRegular

/-! Represent a polynomial over the table field by one list of rational polynomials with a uniform degree bound. -/

namespace SigmaFoam
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaGale (Axis AtMost evaluates)
open SigmaDenominators (regular mem_regular nat_mem)
open SigmaHeavy (Rough)
open SigmaIntegralPaths (Whole Models)
open Polynomial
variable {u : Ultrafilter ℕ} {V a q r x b m y z : ℕ → ℕ} {l : Tendsto V u atTop}
variable {P : Derivation ℚ (U u) (U u)}
variable {f : Polynomial (constantField l)} {W : U u} {k n d : ℕ}
variable {F G H : ℕ → ℚ[X]} {J : ℕ → ℤ[X]}

def Represents (f : Polynomial (constantField l)) (F : ℕ → ℚ[X]) :=
  (∃ d,∀ i,(F i).natDegree< d) ∧
  ∀ j,liftQ u (fun i => (F i).coeff j)=coeff f j

lemma realize (f : Polynomial (constantField l)) : ∃ F,Represents f F := by
  obtain ⟨Q,e⟩ := Polynomial.map_surjective (liftQ u) (fun x => ⟨x.rep,mk_rep _⟩)
    (f.map (algebraMap (constantField l) (U u)))
  refine ⟨fun i => Q.map (Pi.evalRingHom (fun _ => ℚ) i),
    ⟨Q.natDegree+1,fun i => Nat.lt_succ_of_le natDegree_map_le⟩,fun j => ?_⟩
  simp only [coeff_map,Pi.evalRingHom_apply]
  rw [←coeff_map,e,coeff_map]

lemma Represents.small (e : Represents f F) : Small u V plain F := by
  obtain ⟨d,k⟩ := e.1
  apply SigmaTables.polynomials k
  intro j
  apply SigmaLookup.read_mk.mp
  rw [e.2]
  exact (SigmaTables.mem_constants.mp (f.coeff j).property).2

#print axioms Represents
#print axioms realize
#print axioms Represents.small
end
end SigmaFoam
