import SigmaVolume3Presentation
import SigmaVolume3Differential
import SigmaVolume3Menu

/-! Identify the shift and the fixed tests under each projection. -/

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

open SigmaDouble (labels parameters nat_small along_map copiesAt)
variable {T : Set (U u)} {X : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample}

variable {e : Samples u v N a T k K t} {g : I → Choice t}

open SigmaDouble (closureOf rationalDer)
variable {D : Fin 3 → Partial l}
variable {d' : Columns A I → Derivation ℚ (U v) (U v)}

variable {B F : Type} [Field F]
variable {ψ : ℕ → B → Fin 3 → ℚ} {ν : ℕ → B → ℚ}


def tray (a : ℕ → Fin 3 → ℕ) (g : I → Choice t) (ψ : ℕ → B → Fin 3 → ℚ) (n : ℕ) (i : I) :=
  view (a (index t (g i) n)) (shifted a (g i) n) (ψ (index t (g i) n))

def figures (g : I → Choice t) (ν : ℕ → B → ℚ) (n : ℕ) (i : I) :=
  coeff (modulus (t n)) (ν (index t (g i) n))

def taxes (a : ℕ → Fin 3 → ℕ) (g : I → Choice t)
    (ψ : ℕ → B → Fin 3 → ℚ) (ν : ℕ → B → ℚ) (n : ℕ) (i : I) :=
  logs (tray a g ψ n i) (figures g ν n i)

lemma tray_none (i : I) :
    lifts v (tray a g ψ) i none =
    ![variableAt v (shifted a (g i)),copy g a v i 1,copy g a v i 2] := by
  funext k
  fin_cases k <;> rfl

lemma figures_none (i : I) :
    ratios v (figures g ν) i none = 1/atSample v t modulus := by
  rw [atSample,variableAt,liftQ,←map_one (Ultrafield.mk (u:=v) (F:=fun _ => ℚ)),←mk_div]
  rfl

lemma tray_some (e : Samples u v N a T k K t) (i : I) (b : B) :
    lifts v (tray a g ψ) i (some b) =
    fun j => pull (e.projects (g i)) (plot u ψ b j) := by
  funext j
  rw [plot,SigmaCopies.pull_mk]
  rfl

lemma figures_some (e : Samples u v N a T k K t) (i : I) (b : B) :
    ratios v (figures g ν) i (some b) = pull (e.projects (g i)) (dets u ν b) := by
  rw [dets,SigmaCopies.pull_mk]
  rfl

#print axioms tray_none
#print axioms figures_none
#print axioms tray_some
#print axioms figures_some
end
end SigmaVolume3
