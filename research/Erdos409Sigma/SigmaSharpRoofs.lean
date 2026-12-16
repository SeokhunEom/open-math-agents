import SigmaSharpLines

/-! Two affine steps fix the first two square bases, using the parity and divisibility obstruction. -/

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

lemma roofs (D : Partial l) (e : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (f : ∀ᶠ i in u,Step (N i) (r i) (b i) (z i) (c i))
    (u₁ : D (velocity D a)=0) (u₂ : D (velocity D q)=0)
    (v₁ : D (velocity D b)=0) (v₂ : D (velocity D r)=0)
    (w₁ : D (velocity D c)=0) (w₂ : D (velocity D z)=0) :
    velocity D q=0 ∧ velocity D r=0 := by
  have H : ∀ᶠ i in u,(velocity D q).rep i=0 ∧ (velocity D r).rep i=0 := by
    filter_upwards [lines D e u₁ u₂ v₁ v₂,lines D f v₁ v₂ w₁ w₂,e,f,
      l.eventually (eventually_ge_atTop 3)] with i g h x y p
    have pr := x.dst.qp
    have pb := x.dst.ap
    have nz := x.dst.lq
    have na := x.dst.la
    have o : ¬3∣(r i:ℤ) := by
      intro t
      have d : 3∣r i := by exact_mod_cast t
      rcases (Nat.dvd_prime pr).mp d with w|w <;> omega
    have a := SigmaFlat.two g h (by exact_mod_cast x.src.ap.pos)
      (by exact_mod_cast pb.pos) (by exact_mod_cast y.dst.ap.pos)
      (by exact_mod_cast pr.pos)
      ((Int.odd_coe_nat _).mpr (pr.odd_of_ne_two (by omega)))
      ((Int.odd_coe_nat _).mpr (pb.odd_of_ne_two (by omega))) o
    exact ⟨a.1,a.2.1⟩
  exact ⟨(mk_rep _).symm.trans (mk_eq_zero.mpr (H.mono fun _ h => h.1)),
    (mk_rep _).symm.trans (mk_eq_zero.mpr (H.mono fun _ h => h.2))⟩

#print axioms roofs
end
end SigmaSharp
