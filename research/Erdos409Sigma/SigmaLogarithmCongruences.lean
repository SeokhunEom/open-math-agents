import SigmaLogarithmAvoid

/-! A power saving for short lists of congruences between nonconsecutive bases. -/

namespace SigmaLogarithm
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
open SigmaRecover (motion weight)
open SigmaJacobianPlane (coord eval_coord)
open SigmaDouble
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}

theorem congruences (d heightBound : ℕ) :
    ∃ k : ℕ,0<k ∧ ∀ᶠ n : ℕ in atTop,∀ V : Finset (Fin (d+1) → ℤ),V.card^k ≤ n →
      ∃ E : Finset (ℕ × ℕ),E.card^(k+1) ≤ n^k ∧
        ∀ a q,Chain n 3 a q → (∀ j≤2,a j^9 ≤ n^10 ∧ q j^9 ≤ n^10) →
          (∃ p∈V,residue d heightBound n p 0 (q 0) (q 2)) → (q 0,a 0)∈E := by
  let K := fun n (x : ℕ × ℕ) p => ∃ a q,Chain n 3 a q ∧
    (∀ j≤2,a j^9 ≤ n^10 ∧ q j^9 ≤ n^10) ∧ residue d heightBound n p 0 (q 0) (q 2) ∧ (q 0,a 0)=x
  have b : saving K := by
    apply savings
    intro u N x y l w g t
    choose! A R s c v e using fun i (h : K (N i) (x i) (y i)) => h
    have z : Broad u N (start R A 0) := by
      intro k E f
      filter_upwards [w k E f,t] with i p h
      exact fun f => p (by rw [←e i h];exact f)
    have n : ∀ j≤2,narrow u N A R j := by
      intro j hj
      exact ⟨t.mono fun i h => ⟨((s i h).1 j (by omega)).1.pos,(c i h j hj).1⟩,
        t.mono fun i h => ⟨((s i h).1 j (by omega)).2.1.pos,(c i h j hj).2⟩⟩
    have y₀ := t.mono fun i h => s i h
    have y₁ := t.mono fun i h => v i h
    let Y := fun j : Fin (d+1) => (⟨liftQ u (fun i => (y i j:ℚ)),
      coefficient l (g.map fun p => p j) (y₁.mono fun _ e => e.2.1 j)⟩ : constants l)
    have d₀ (j) : (Y j : U u)=liftQ u (fun i => (y i j:ℚ)) := rfl
    apply free l y₀ z n (poly Y) (live (y₁.mono fun _ p => p.1) d₀)
    rw [transfer _ d₀]
    exact divide_int (y₁.mono fun _ p => p.2.2)
      (y₀.mono fun _ m => (m.1 2 (by decide)).2.1)
  obtain ⟨k,p,t⟩ := b
  refine ⟨k,p,?_⟩
  filter_upwards [t] with n t
  intro V g
  obtain ⟨E,v,e⟩ := t V g
  refine ⟨E,v,?_⟩
  rintro a q w s ⟨j,m,r⟩
  exact e _ ⟨j,m,a,q,w,s,r,rfl⟩

#print axioms congruences
end
end SigmaLogarithm
