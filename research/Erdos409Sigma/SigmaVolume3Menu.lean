import SigmaVolume3Bound

/-! Adjoin the shift to a family of fixed tests. -/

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

variable {B F : Type} [Field F]
variable {ψ : ℕ → B → Fin 3 → ℚ} {ν : ℕ → B → ℚ}


def view (a : Fin 3 → ℕ) (w : ℕ) (x : B → Fin 3 → ℚ) : Option B → Fin 3 → ℚ
  | none => ![w,a 1,a 2]
  | some b => x b

def coeff (M : ℕ) (ν : B → ℚ) : Option B → ℚ
  | none => 1/M
  | some b => ν b

def logs (x : Option B → Fin 3 → ℚ) (y : Option B → ℚ) (b : Option B) :=
  y b / ∏ j,x b j

def plot (u : Ultrafilter ℕ) (ψ : ℕ → B → Fin 3 → ℚ) (b : B) (j : Fin 3) :=
  liftQ u (fun n => ψ n b j)

def dets (u : Ultrafilter ℕ) (ν : ℕ → B → ℚ) (b : B) :=
  liftQ u (fun n => ν n b)

lemma eval_logs (x : ℕ → Option B → Fin 3 → ℚ) (y : ℕ → Option B → ℚ)
    (b : Option B) (n : ∀ j,plot u x b j≠0) :
    dets u (fun m => logs (x m) (y m)) b * ∏ j,plot u x b j=dets u y b := by
  have p : (∏ j,plot u x b j) = liftQ u (fun m => ∏ j,x m b j) :=
    SigmaDouble.liftprod u (fun n => x n b)
  have r := prod_ne_zero_iff.mpr fun j (_ : j∈(univ : Finset (Fin 3))) => n j
  rw [p] at r ⊢
  change Ultrafield.mk (u:=u) ((fun m => y m b)/(fun m => ∏ j,x m b j)) * _ =
    Ultrafield.mk (u:=u) (fun m => y m b)
  rw [mk_div,div_mul_cancel₀ _ r]

#print axioms eval_logs
end
end SigmaVolume3
