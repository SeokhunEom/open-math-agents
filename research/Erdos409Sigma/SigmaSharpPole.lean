import SigmaSharpRoofs

/-! The transition slope has a large denominator if the new base is fixed in the cofactor direction. -/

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

lemma source_mem (l : Tendsto N u atTop) (a q : ℕ → ℕ) (j : Bool) :
    pair u a q j∈belongs l a q := by
  exact le_acl _ (subset_adjoin (constants l) (Set.range (pair u a q)) ⟨j,rfl⟩)

lemma out_mem (e : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (ha : variableAt u a∈belongs l s₁ z) (hq : variableAt u q∈belongs l s₁ z)
    (hr : variableAt u r∈belongs l s₁ z) :
    variableAt u b∈belongs l s₁ z := by
  have h := SigmaBracketBound.step e
  have n : variableAt u r≠0 := mk_ne_zero.mpr
    (e.mono fun _ t => Nat.cast_ne_zero.mpr t.dst.qp.pos.ne')
  rw [(eq_div_iff (pow_ne_zero 2 n)).mpr (eq_sub_of_add_eq h)]
  exact div_mem (sub_mem (mul_mem (add_mem ha (one_mem _))
    (add_mem (add_mem (pow_mem hq _) hq) (one_mem _))) (one_mem _)) (pow_mem hr _)

lemma pole_size (h : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (e : variableAt u r*W=variableAt u (SigmaThreeMin.phi ∘ q)) :
    W≠0 ∧ ∀ᶠ i in u,rate r i≤log (W.rep i).den := by
  have p : ∀ᶠ i in u, (r i:ℚ)*W.rep i = (SigmaThreeMin.phi (q i):ℚ) := by
    rw [←mk_rep W] at e
    unfold variableAt at e
    rw [←map_mul] at e
    exact mk_eq_mk.mp e
  have g : ∀ᶠ i in u,W.rep i≠0 ∧ rate r i≤log (W.rep i).den := by
    filter_upwards [p,h] with i pi t
    have nr := t.dst.qp.pos
    have m : 0<SigmaThreeMin.phi (q i) := by unfold SigmaThreeMin.phi;omega
    have f : W.rep i=(SigmaThreeMin.phi (q i):ℚ)/(r i:ℚ) :=
      (eq_div_iff (by positivity)).mpr ((mul_comm ..).trans pi)
    rw [f]
    have v := den_ratio nr m t.unit_b.2.symm
    rw [den_eq,SigmaDenominators.cost] at v
    exact ⟨by positivity,v⟩
  exact ⟨fun j => (mk_ne_zero.mpr (g.mono fun _ s => s.1)) ((mk_rep W).trans j),g.mono fun _ s => s.2⟩

#print axioms source_mem
#print axioms out_mem
#print axioms pole_size
end
end SigmaSharp
