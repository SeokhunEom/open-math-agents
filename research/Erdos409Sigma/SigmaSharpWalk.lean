import SigmaSharpSurface

/-! Build both the surface and its next step from three transitions. -/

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
variable {m n : ℕ → ℕ}
open SigmaCofactor (start shift forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ} {j : ℕ}

abbrev Independent (l : Tendsto N u atTop) (A R : ℕ → ℕ → ℕ) (j : ℕ) :=
  AlgebraicIndependent (constants l) (pair u (atIndex A j) (atIndex R j))

theorem walk (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (R i)) (d : Broad u N (start R A 0))
    (g : Independent l A R 0) (w : Independent l A R 1)
    (m : ∀ j≤2,near u N (atIndex A j)) (n : ∀ j≤2,near u N (atIndex R j))
    (ax : axes P Q (pair u (atIndex A 0) (atIndex R 0))) :
    Walk (atIndex A 0) (atIndex R 0) (atIndex R 1) (atIndex A 1)
      (atIndex R 2) (atIndex A 2) P Q := by
  have l₀ : ∀ᶠ i in u,Chain (N i) 2 (A i) (R i) :=
    s.mono fun _ t => ⟨fun j _ => t.1 j (by omega),fun j _ => t.2 j (by omega)⟩
  have l₁ : ∀ᶠ i in u,Chain (N i) 2 (shift A 1 i) (shift R 1 i) :=
    s.mono fun _ t => ⟨fun j _ => t.1 (1+j) (by omega),fun j _ => t.2 (1+j) (by omega)⟩
  obtain ⟨S,T,k,_⟩ := SigmaTables.axes_exist w
  have f := patch l₀ (pair_broad d) g (m 0 (by decide)) (m 1 (by decide)) ax
  have h := patch l₁ (pair_broad (forward s d 1 (by decide))) w
    (m 1 (by decide)) (m 2 (by decide)) k
  refine ⟨f,h.step,?_,h.room,(m _ (by decide)).light,(n _ (by decide)).light,
    (m _ (by decide)).light,(n _ (by decide)).light,(m _ (by decide)).light,(n _ (by decide)).light⟩
  have y := output f.step (source_mem l (atIndex A 0) (atIndex R 0) true)
    (source_mem l (atIndex A 0) (atIndex R 0) false) f.next
  have t := acl_mono (under y f.next)
  rw [belongs,acl_acl] at t
  exact t h.next

#print axioms walk
end
end SigmaSharp
