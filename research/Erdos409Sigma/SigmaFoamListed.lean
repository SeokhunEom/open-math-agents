import SigmaFoamEvaluate

/-! Small lists of polynomials of bounded degree give elements of the seed field whenever their values have bounded height. -/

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

theorem listed (s : Seed l a) (w : Small u V plain F) (d : ∀ᶠ i in u,(F i).natDegree< k)
    (g : ∀ᶠ i in u,(F i).eval (a i:ℚ)=x i) (b : ∀ᶠ i in u,x i≤ V i^n) :
    N u x∈base l a := by
  let T : Set (U u) := {N u a}
  let E := SigmaTri.cl ((SigmaWidePath.Tables l : Set (U u)) ∪ T)
  have inE : (SigmaWidePath.Tables l : Set (U u)) ∪ T⊆(E : Set (U u)) :=
    fun _ c => le_acl _ (subset_adjoin ℚ _ c)
  have y : N u x∈E := by
    have e : liftQ u (fun i => (F i).eval (a i:ℚ))=N u x := mk_eq_mk.mpr g
    rw [←e,lifting d]
    apply sum_mem
    intro j _
    have c : liftQ u (fun i => (F i).coeff j)∈SigmaWidePath.Tables l :=
      SigmaLookup.read_mk.mpr (w.map (fun f => f.coeff j))
    exact mul_mem (inE (.inl c)) (pow_mem (inE (.inr (Set.mem_singleton _))) _)
  have z := SigmaWave.trim l (T:=T) (by rintro _ rfl;exact s.small)
    (SigmaDouble.nat_small l b) y
  apply mem_acl.mpr
  exact mem_acl.mp z

#print axioms listed
end
end SigmaFoam
