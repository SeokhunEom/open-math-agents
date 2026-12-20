import SigmaJac3Scale

/-! The three-transition record and the three initial inputs recover the starting pair. -/

namespace SigmaTripleStep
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
open SigmaVolume3 (field cube Good Dual Works Rule plot dets)
open SigmaThreeMin (Step)
open SigmaLocal3 (Valid Mode input stage slope price gross score)
open SigmaCorrespondence (phi)
open SigmaBorder (High Scale Order)
open SigmaPlace (prime_nz)
open SigmaExcess (den_eq)
variable {a q r b z c t : ℕ → ℕ} {D : Fin 3 → Partial l} {X : Fin 3 → U u}
variable {x y w Y : U u} {k K : ℕ} {ε α β γ : ℝ}
open SigmaTables (atIndex record)
open SigmaSieve (Chain)
open SigmaCofactor (shift start forward)
open SigmaJac3 (triple Context bracket ok ahead)
variable {A R : ℕ → ℕ → ℕ} {m j : ℕ}


lemma record_broad (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (R i))
    (d : Broad u N (SigmaTables.input (atIndex A 0) (atIndex R 0))) :
    Broad u N (record R A 3) := by
  let t := fun (v : Option (Fin 3) → ℕ) (j : Bool) =>
    if j then v none/(v (some 0))^2 else v (some 0)
  apply d.map t
  filter_upwards [s] with i e
  funext j
  have p : 0<R i 0 := (e.1 0 (by decide)).2.1.pos
  cases j
  · rfl
  exact (Nat.mul_div_cancel _ (pow_pos p 2)).symm

lemma broad (d : Broad u N (SigmaTables.input a q)) (r : ℕ → ℕ) :
    Broad u N (triple a q r) := by
  apply d.map (fun (v : Fin 3 → ℕ) (j : Bool) => if j then v 0 else v 1)
  filter_upwards with i
  funext j
  cases j <;> rfl

lemma base (R A : ℕ → ℕ → ℕ) (u : Ultrafilter ℕ) :
    coords u (record R A 3) none =
      variableAt u (atIndex A 0)*(variableAt u (atIndex R 0))^2 := by
  rw [coords,variableAt,variableAt,variableAt,←map_pow,←map_mul]
  congr 1
  ext i
  simp only [record,SigmaSaving.entries,atIndex,Pi.mul_apply,Pi.pow_apply,Nat.cast_mul,Nat.cast_pow]

#print axioms record_broad
#print axioms broad
#print axioms base
end
end SigmaTripleStep
