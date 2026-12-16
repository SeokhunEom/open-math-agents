import SigmaAffineFull

/-! Power savings for planes in the first three bases with a fixed power in the middle. -/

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
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}

def meets (d : ℕ) (p : Fin 4 → ℚ) (q r z : ℕ) :=
  p≠0 ∧ ∑ i,p i*row4 (q:ℚ) r z d i=0

lemma lift_row (u : Ultrafilter ℕ) (R : ℕ → ℕ → ℕ) (d : ℕ) :
    row4 (variableAt u (atIndex R 0)) (variableAt u (atIndex R 1))
      (variableAt u (atIndex R 2)) d =
      fun t => liftQ u (fun i => row4 (R i 0:ℚ) (R i 1) (R i 2) d t) := by
  funext t
  fin_cases t
  · rfl
  · exact (map_one (liftQ u)).symm
  · exact (map_pow (liftQ u) (fun i => (R i 1:ℚ)) d).symm
  rfl

theorem planes (d : ℕ) (hd : d≠0) :
    ∃ k : ℕ,0<k ∧ ∀ᶠ n : ℕ in atTop,∀ V : Finset (Fin 4 → ℚ),V.card^k ≤ n →
      ∃ E : Finset (ℕ × ℕ),E.card^(k+1) ≤ n^k ∧
        ∀ a q,Chain n 3 a q → (∀ j≤2,a j^9 ≤ n^10 ∧ q j^9 ≤ n^10) →
          (∃ p∈V,meets d p (q 0) (q 1) (q 2)) → (q 0,a 0)∈E := by
  let K := fun n (x : ℕ × ℕ) p => ∃ a q,Chain n 3 a q ∧
    (∀ j≤2,a j^9 ≤ n^10 ∧ q j^9 ≤ n^10) ∧ meets d p (q 0) (q 1) (q 2) ∧ (q 0,a 0)=x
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
    have h := full l (t.mono fun i h => s i h) z n hd
    rw [lift_row] at h
    have o := t.mono fun i h => v i h
    have j := nonvanishing h g (o.mono fun _ w => w.1)
    obtain ⟨i,p,r⟩ := (j.and o).exists
    exact p r.2
  obtain ⟨k,p,t⟩ := b
  refine ⟨k,p,?_⟩
  filter_upwards [t] with n t
  intro V g
  obtain ⟨E,v,e⟩ := t V g
  refine ⟨E,v,?_⟩
  rintro a q w s ⟨j,m,r⟩
  exact e _ ⟨j,m,a,q,w,s,r,rfl⟩

#print axioms lift_row
#print axioms planes
end
end SigmaAffine
