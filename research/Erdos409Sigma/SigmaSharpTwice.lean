import SigmaSharpPatch

/-! The Hamiltonian vector field of a function of height at most one eighth acts affinely on the low coordinates. -/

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

lemma Patch.twice (f : Patch a q r b P Q) (tx : X∈belongs l a q) (ty : Y∈belongs l a q)
    (sx : short u N X) (sy : low u N Y) :
    let D := coord (variableAt u r) P Q X
    D (D Y)=0 := by
  intro D
  by_contra t
  have v : D Y≠0 := fun g => t (by rw [g,map_zero])
  have av := affordable sx
  have U := (rate_top l).eventually (eventually_gt_atTop 0)
  have b₀ := basic f.step f.many f.free f.basis (mem_acl.mp tx) (mem_acl.mp ty) av
    (by filter_upwards [sy,U] with i h p using h.2.trans p.le)
    (W:=D Y) (eval_coord ..) v
  have w : ∀ᶠ i in u,height ((D Y).rep i) ≤ 37/100 * rate N i := by
    filter_upwards [U,sx,sy,f.room,b₀ (1/200) (by norm_num)] with i p x y h e
    exact shrink p x y.1 y.2 h e
  have c₀ := basic f.step f.many f.free f.basis (mem_acl.mp tx)
    (mem_acl.mp (coord_mem f.basis f.next tx ty)) av (by
      filter_upwards [w,U] with i s p
      exact (den_le_height _).trans (by linarith only [s,p]))
    (W:=D (D Y)) (eval_coord ..) t
  have nt := mk_ne_zero.mp (show liftQ u (D (D Y)).rep ≠ 0 by rwa [mk_rep])
  obtain ⟨i,p,x,y,z,g⟩ := (U.and (sx.and (w.and
    ((c₀ (1/200) (by norm_num)).and nt)))).exists
  exact annihilate p x y z g

#print axioms Patch.twice
end
end SigmaSharp
