import SigmaTriPropagation
import SigmaOrbitBox
import SigmaSharpShrink
import SigmaSharpField

/-! Evaluate integer polynomials at an arbitrary tuple of integral generators. -/

namespace SigmaBox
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
open SigmaTables (Broad constants plain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {d k m n : ℕ} {z : Fin d → ℕ → ℕ} {r x y p : ℕ → ℕ} {f g : ℕ → Param d} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}

abbrev args (z : Fin d → ℕ → ℕ) (i : ℕ) (j : Fin d) : ℤ := z j i

def integral (u : Ultrafilter ℕ) : (ℕ → ℤ) →+* U u :=
  (liftQ u).comp (RingHom.pi fun i =>
    (Int.castRingHom ℚ).comp (Pi.evalRingHom (fun _ : ℕ => ℤ) i))

def evaluate (z : Fin d → ℕ → ℕ) : (ℕ → Param d) →+* (ℕ → ℤ) :=
  RingHom.pi fun i => (MvPolynomial.eval (args z i)).comp
    (Pi.evalRingHom (fun _ : ℕ => Param d) i)

def code (u : Ultrafilter ℕ) (z : Fin d → ℕ → ℕ) := (integral u).comp (evaluate z)

lemma integral_def (t : ℕ → ℤ) :
    integral u t = liftQ u (fun i => (t i:ℚ)) := rfl

lemma input (x : ℕ → ℕ) : integral u (fun i => (x i:ℤ))=variableAt u x := by
  simp [integral_def,variableAt]

def Entry (l : Tendsto N u atTop) (z : Fin d → ℕ → ℕ) (f : ℕ → Param d) :=
  Small u N plain f ∧ code u z f∈small (rate_top l)

lemma Entry.mul (s : Entry l z f) (t : Entry l z g) : Entry l z (f*g) :=
  ⟨(s.1.pair t.1).map (fun x => x.1*x.2),by rw [map_mul];exact mul_mem s.2 t.2⟩

lemma Entry.one (l : Tendsto N u atTop) (z : Fin d → ℕ → ℕ) : Entry l z 1 :=
  ⟨table u N plain (fun _ _ => 1),by rw [map_one];exact one_mem _⟩

lemma Entry.add (s : Entry l z f) (t : Entry l z g) : Entry l z (f+g) :=
  ⟨(s.1.pair t.1).map (fun x => x.1+x.2),by rw [map_add];exact add_mem s.2 t.2⟩

#print axioms integral_def
#print axioms input
#print axioms Entry.mul
#print axioms Entry.one
#print axioms Entry.add
end
end SigmaBox
