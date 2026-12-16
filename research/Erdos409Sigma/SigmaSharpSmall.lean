import SigmaSharpTransverse

/-! On this two-step surface every algebraic element of logarithmic height at most log N divided by eight is constant. -/

namespace SigmaSharp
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
open SigmaDouble
open SigmaTables (Broad plain coords input)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {N a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ}
open SigmaUltralog (Z)
open SigmaTables (constants Partial Surface)
open SigmaGenericPair (pair)
open SigmaThreeMin (Step)
variable {b r : ℕ → ℕ} {T : Set (U u)} {X Y : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample} {P Q : Partial l}
variable {W : U u} {ε : ℝ}
open SigmaOrbit (boundedHeight)
open SigmaTables (atIndex)
variable {B : ℕ → ℝ}
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)
open SigmaJacobianPlane (coord eval_coord)
open SigmaTables (axes jac)
variable {s₁ z c : ℕ → ℕ}

structure Walk {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
    (a q r b z c : ℕ → ℕ) (P Q : Partial l) : Prop extends Patch a q r b P Q where
  step' : ∀ᶠ i in u,Step (N i) (r i) (b i) (z i) (c i)
  next' : variableAt u z ∈ belongs l a q
  room' : margin u N b r z
  la : low u N (variableAt u a)
  lq : low u N (variableAt u q)
  lb : low u N (variableAt u b)
  lr : low u N (variableAt u r)
  lc : low u N (variableAt u c)
  lz : low u N (variableAt u z)

variable (e : Walk a q r b z c P Q)
include e

lemma Walk.b_mem : variableAt u b ∈ belongs l a q :=
  out_mem e.step (source_mem l a q true) (source_mem l a q false) e.next

lemma Walk.c_mem : variableAt u c ∈ belongs l a q :=
  out_mem e.step' e.b_mem e.next e.next'

theorem Walk.small (v : X∈belongs l a q) (s : short u N X) : X∈constants l := by
  let D := coord (variableAt u r) P Q X
  have w {n : ℕ → ℕ} (t : variableAt u n∈belongs l a q) (p : low u N (variableAt u n)) :
      D (velocity D n)=0 := e.toPatch.twice v t s p
  obtain ⟨p,q⟩ := roofs D e.step e.step'
    (w (source_mem l a q true) e.la) (w (source_mem l a q false) e.lq)
    (w e.b_mem e.lb) (w e.next e.lr) (w e.c_mem e.lc) (w e.next' e.lz)
  exact e.toPatch.transverse v p q

#print axioms Walk.small
end
end SigmaSharp
