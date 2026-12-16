import SigmaSharpAreas

/-! After division by the next square base the denominator of the change factor stays the same. -/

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

variable (e : Walk a q r b z c P Q)
include e

lemma Walk.represent :
    ∀ᶠ i in u,(z i:ℚ)*(factor P Q r b z).rep i=(area P Q r b r).rep i ∧
      ((SigmaThreeMin.phi (r i)):ℚ)*(factor P Q r b z).rep i =
        (z i:ℚ)*(area P Q r c r).rep i+(((2*c i:ℕ):ℚ))*(area P Q r z r).rep i := by
  have p := e.multiply
  have g := e.change
  rw [←mk_rep (factor P Q r b z),←mk_rep (area P Q r b r)] at p
  rw [←mk_rep (factor P Q r b z),←mk_rep (area P Q r c r),←mk_rep (area P Q r z r)] at g
  unfold variableAt at p g
  simp only [←map_ofNat (liftQ u),←map_mul,←map_add] at p g
  filter_upwards [mk_eq_mk.mp p,mk_eq_mk.mp g] with i pi gi
  push_cast
  exact ⟨pi,gi⟩

lemma Walk.no_loss :
    ∀ᶠ i in u,((factor P Q r b z).rep i).den=((area P Q r b r).rep i).den := by
  filter_upwards [e.represent,e.step',e.toPatch.den_small e.c_mem e.next,
    e.toPatch.den_small e.next' e.next] with i x t y w
  exact cancel x.1 x.2 t.dst.qp t.unit_b.2.symm (y.trans t.dst.lq) (w.trans t.dst.lq)

#print axioms Walk.represent
#print axioms Walk.no_loss
end
end SigmaSharp
