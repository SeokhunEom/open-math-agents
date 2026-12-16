import SigmaAffineGraph

/-! The middle parameter itself cannot lift to an algebraic function of the state. -/

namespace SigmaAffine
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaPlace
open Polynomial
variable {P₁ Q₁ : Partial l} {v g h : U u}
open SigmaBranch (flow flow_a flow_q zeroAt clear_third contains)
open SigmaRecover
variable {α β γ : U u}

lemma nowhere (e : Window b r z c P₁ Q₁) (x : U u) :
    eqn (variableAt u b*variableAt u r^2) x ≠ 0 := by
  let B := fun i => (b i:ℚ)
  let R := fun i => (r i:ℚ)
  have m : liftQ u (eqn (B*R^2) x.rep) ≠ 0 := by
    apply mk_ne_zero.mpr
    filter_upwards [e.step] with i s
    change eqn ((b i:ℚ)*(r i:ℚ)^2) (x.rep i) ≠ 0
    intro k
    have a : 1≤(b i:ℚ)*(r i:ℚ)^2 := by
      have t := s.src.ap.pos
      have p := s.src.qp.pos
      exact_mod_cast (show 1≤b i*r i^2 from Nat.succ_le_of_lt (by positivity))
    have h : SigmaRecover.obstruction ((b i:ℚ)*(r i:ℚ)^2) (-(x.rep i)) 1=0 := by
      unfold SigmaRecover.obstruction
      unfold eqn phi at k
      linear_combination k
    exact one_ne_zero (force_zero a h).2
  simp only [eqn,phi,map_add,map_pow,map_one,map_mul,mk_rep] at m
  exact m

lemma missing (e : Window b r z c P₁ Q₁) : variableAt u r ∉ lifted e := by
  rintro ⟨x,h,g⟩
  have a := linkH e
  have t : Link l r z 1 1 := Link.same e (one_mem _)
  have j := ((a.mul g.phi).add ((g.pow 3).mul (g.add t))).diff
  change zeroAt u z (eqn (variableAt u b*variableAt u r^2) x-
    eqn (graph (variableAt u r)) (variableAt u r)) at j
  rw [graph_eq,sub_zero] at j
  have b₀ : variableAt u b*variableAt u r^2∈(stateField l b r).acl :=
    (stateField l b r).le_acl (subset_adjoin _ _ (Set.mem_singleton _))
  exact algebraic_unit e.prime (state e)
    (mem_acl.mp (add_mem (mul_mem b₀ (add_mem (add_mem (pow_mem h _) h) (one_mem _)))
      (mul_mem (pow_mem h _) (add_mem h (one_mem _))))) (nowhere e x) j

#print axioms nowhere
#print axioms missing
end
end SigmaAffine
