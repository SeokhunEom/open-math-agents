import SigmaVolume3Bound

/-! Transport a full determinant through a field embedding. -/

namespace SigmaVolume3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ} {a : ℕ → Fin 3 → ℕ}

variable {E F K : Type} [Field E] [Field F] [Field K] [Algebra K E] [CharZero F]
lemma cube_map (h : E →+* F)
    (D : Fin 3 → Derivation K E E) (d : Fin 3 → Derivation ℚ F F) {x : Fin 3 → E}
    (p : ∀ i j,d i (h (x j))=h (D i (x j))) :
    cube d (fun j => h (x j))=h (cube D x) := by
  simp only [cube,Matrix.det_fin_three,Matrix.of_apply,p,map_mul,map_add,map_sub]

lemma cube_first {d : Fin 3 → Derivation ℚ F F} (x y z : F)
    (e : ∀ k,d k y=if k=1 then 1 else 0) (i : ∀ k,d k z=if k=2 then 1 else 0) :
    cube d ![x,y,z]=d 0 x := by
  simp [cube,Matrix.det_fin_three,e,i]

#print axioms cube_map
#print axioms cube_first
end
end SigmaVolume3
