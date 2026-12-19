import SigmaTriScalar
import SigmaRelativeBudgetAll

/-! Normalize a relative Jacobian bound by a chart-independent factor in the ultrafield. -/

namespace SigmaTri
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Finset SigmaRank
open SigmaVolumeModel SigmaVolumeTest SigmaSum
variable {u : Ultrafilter ℕ} {T : ℕ → ℝ}
variable {I J : Type} [Fintype I] [Finite J]

lemma normalize {f : J → I → U u} {g h : J → U u} {z : U u}
    (b : Budget u T f g) (n : ∀ j i,f j i ≠ 0) (m : ∀ j,g j ≠ 0)
    (w : z ≠ 0) (e : ∀ j,h j = g j*z) : Budget u T f h := by
  have nx := eventually_all.mpr fun j => eventually_all.mpr fun i => away (n j i)
  have ny := eventually_all.mpr fun j => away (m j)
  have r : ∀ᶠ t in u,∀ j,(h j).rep t=(g j).rep t*z.rep t := by
    refine eventually_all.mpr fun j => ?_
    rw [e]
    exact SigmaRelativeBudget.rep_mul _ _
  intro ε ep
  filter_upwards [nx,ny,away w,r,b ε ep] with t nw no z₀ y v sel
  exact (scaling (f:=fun j i => (f j i).rep t) (g:=fun j => (g j).rep t)
    (h:=fun j => (h j).rep t) nw no z₀ y sel).trans (v sel)

#print axioms normalize
end
end SigmaTri
