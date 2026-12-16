import SigmaRecoverOuter

/-! A power saving for any sufficiently short list of bounded-degree equations between the first and third square bases. -/

namespace SigmaRecover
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
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}
open MvPolynomial SigmaPlace
open SigmaCofactor (shift)
open SigmaTables (coords)
variable {j : ℕ}

def argument (q z : ℕ) (i : Bool) := if i then q else z

def pass (d : ℕ) (p : MvPolynomial Bool ℚ) (q z : ℕ) :=
  p∈restrictDegree Bool ℚ d ∧ p≠0 ∧ aeval (SigmaPaint.point (argument q z)) p=0

theorem curves (d : ℕ) :
    ∃ k : ℕ,0<k ∧ ∀ᶠ n : ℕ in atTop,∀ V : Finset (MvPolynomial Bool ℚ),V.card^k ≤ n →
      ∃ E : Finset (ℕ × ℕ),E.card^(k+1) ≤ n^k ∧
        ∀ a q,Chain n 3 a q → (∀ j≤2,a j^9 ≤ n^10 ∧ q j^9 ≤ n^10) →
          (∃ p∈V,pass d p (q 0) (q 2)) → (q 0,a 0)∈E := by
  let K := fun n (x : ℕ × ℕ) p => ∃ a q,Chain n 3 a q ∧
    (∀ j≤2,a j^9 ≤ n^10 ∧ q j^9 ≤ n^10) ∧ pass d p (q 0) (q 2) ∧ (q 0,a 0)=x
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
    let B := fun i => argument (R i 0) (R i 2)
    have a : coords u B=pair u (atIndex R 0) (atIndex R 2) := by funext i;cases i <;> rfl
    have h := outer l (t.mono fun i h => s i h) z n
    rw [←a] at h
    exact SigmaTables.no_relation (d:=d) h g (t.mono fun i h => v i h)
  obtain ⟨k,p,t⟩ := b
  refine ⟨k,p,?_⟩
  filter_upwards [t] with n t
  intro V g
  obtain ⟨E,v,e⟩ := t V g
  refine ⟨E,v,?_⟩
  rintro a q w s ⟨j,m,r⟩
  exact e _ ⟨j,m,a,q,w,s,r,rfl⟩

#print axioms curves
end
end SigmaRecover
