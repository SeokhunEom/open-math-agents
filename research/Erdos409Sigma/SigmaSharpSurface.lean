import SigmaSharpBounds

/-! Construct the algebraic surface with independence required only over unlabelled constants. -/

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

lemma pair_broad (d : Broad u N (start R A j)) :
    Broad u N (input (atIndex A j) (atIndex R j)) :=
  d.map (fun v : Bool → ℕ => (v false,v true)) (.of_forall fun _ => rfl)

lemma patch (s : ∀ᶠ i in u,Chain (N i) 2 (A i) (R i))
    (d : Broad u N (input (atIndex A 0) (atIndex R 0)))
    (g : AlgebraicIndependent (constants l) (pair u (atIndex A 0) (atIndex R 0)))
    (m : near u N (atIndex A 0)) (n : near u N (atIndex A 1))
    (ax : axes P Q (pair u (atIndex A 0) (atIndex R 0))) :
    Patch (atIndex A 0) (atIndex R 0) (atIndex R 1) (atIndex A 1) P Q := by
  have e := s.mono fun _ t => SigmaTables.step t
  have f : ∀ᶠ i in u,SigmaSaving.Margin 2 2 (N i) (R i) (A i) := by
    filter_upwards [l.eventually (eventually_ge_atTop 256),s,m.product n l] with i p t h
    exact SigmaTables.low_product p t h
  refine ⟨e,d,SigmaTables.arbitrary g ?_,ax,m.gap n e,?_⟩
  · intro b
    cases b <;> apply mk_mem_bddHeight.mpr
    all_goals refine ⟨(3:ℕ),?_⟩
    · filter_upwards [e] with i t
      rw [log_nat t.src.qp.pos.ne']
      exact log_power t.src.qp.pos (t.src.base.trans (Nat.pow_le_pow_right t.src.scale (by decide)))
    filter_upwards [e] with i t
    rw [log_nat t.src.ap.pos.ne']
    exact log_power t.src.ap.pos t.src.other
  rw [belongs,mem_acl]
  by_contra t
  apply SigmaTables.dependence (l:=l) (by decide : 0<2) (by decide : 0<2) f
    (SigmaTables.broad_record s d)
  apply SigmaTables.arbitrary _ (SigmaTables.capped f l)
  exact SigmaTables.scale_first g t rfl rfl (SigmaTables.base R A u)

#print axioms patch
end
end SigmaSharp
