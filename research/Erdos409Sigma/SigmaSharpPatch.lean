import SigmaSharpShrink

/-! Differentiating the algebraic input surface and recording the margin in logarithmic coordinates. -/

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
variable {e : Samples u v N a q T k K t} {g : I → Choice t}
variable {W : U u} {ε : ℝ}
open SigmaOrbit (boundedHeight)
open SigmaTables (atIndex)
variable {B : ℕ → ℝ}
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)
open SigmaJacobianPlane (coord eval_coord)
open SigmaTables (axes jac)
variable {s₁ z c : ℕ → ℕ}

abbrev belongs (l : Tendsto N u atTop) (a q : ℕ → ℕ) :=
  (Surface l (pair u a q)).acl

lemma inside {X : U u} :
    X∈belongs l a q ↔ X∈SigmaBracketBound.fieldAt
      ((constants l : Set (U u)) ∪ Set.range (pair u a q)) := by
  rw [belongs,SigmaBracketBound.fieldAt,mem_acl,mem_acl]
  exact SigmaBracketBound.base_iff (K:=SigmaTables.constantField l) (A:=Set.range (pair u a q))

lemma coord_mem (ax : axes P Q (pair u a q)) (f : W∈belongs l a q)
    (g : X∈belongs l a q) (h : Y∈belongs l a q) :
    coord W P Q X Y ∈ belongs l a q := by
  rw [eval_coord,inside]
  exact ax.member (Set.Subset.refl _) (inside.mp f) (inside.mp g) (inside.mp h)

def short (u : Ultrafilter ℕ) (N : ℕ → ℕ) (X : U u) :=
  ∀ᶠ i in u,height (X.rep i) ≤ rate N i/8

def low (u : Ultrafilter ℕ) (N : ℕ → ℕ) (Y : U u) :=
  ∀ᶠ i in u,height (Y.rep i) ≤ 10*rate N i/9 ∧ den (Y.rep i) ≤ 0

def margin (u : Ultrafilter ℕ) (N a q r : ℕ → ℕ) :=
  ∀ᶠ i in u,rate a i+rate q i-rate r i-rate N i ≤ rate N i/9

structure Patch {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
    (a q r b : ℕ → ℕ) (P Q : Partial l) : Prop where
  step : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i)
  many : Broad u N (input a q)
  free : AlgebraicIndependent (lookup l plain) (pair u a q)
  basis : axes P Q (pair u a q)
  room : margin u N a q r
  next : variableAt u r ∈ belongs l a q

lemma affordable (h : short u N X) : ∀ᶠ i in u,den (X.rep i) ≤ rate N i := by
  filter_upwards [h] with i hi
  have t := cost_pos (X.rep i)
  rw [←den_eq] at t
  linarith only [hi,t,den_le_height (X.rep i)]

#print axioms coord_mem
#print axioms affordable
end
end SigmaSharp
