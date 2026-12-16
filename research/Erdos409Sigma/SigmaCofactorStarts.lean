import SigmaCofactorHeight

/-! A power saving for all starts with four small cofactors. Merging and repetitions are allowed. -/

namespace SigmaCofactor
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
open SigmaGenericPair (pair atPoint column evaluate)
open SigmaLookup (Short Small)
open SigmaLong (eqn eqn_bi)
open SigmaAtlas (Bidegree)
open SigmaRigidPaths (OnAny)
open Polynomial
variable {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J : Type} {c : ℕ → J} {h k m n : ℕ}
open SigmaTables (Broad atIndex input)
open SigmaSieve (Chain)
open SigmaOrbit (boundedHeight)
variable {A Q : ℕ → ℕ → ℕ} {j : ℕ}

theorem starts :
    ∃ d : ℕ,0<d ∧ ∀ᶠ N : ℕ in atTop,
      ∃ E : Finset (ℕ × ℕ), E.card^(d+1) ≤ N^d ∧
        ∀ a q,Chain N 5 a q → (∀ i≤3,a i^d ≤ N^(d+1)) → (q 0,a 0)∈E := by
  let R := fun (n k : ℕ) (z : ℕ × ℕ) => ∃ a q,Chain n 5 a q ∧
    (∀ i≤3,a i^k ≤ n^(k+1)) ∧ (q 0,a 0)=z
  have h : SmallLists R := by
    by_contra v
    obtain ⟨u,N,d,f,l,t,b,w⟩ := compact R v
    choose! A Q s m e using fun i (p : R (N i) (d i) (f i)) => p
    have a : Broad u N (start Q A 0) := by
      intro k V z
      filter_upwards [b k V z,w] with i hi pi
      exact fun y => hi (e i pi ▸ (show (Q i 0,A i 0)∈V (N i) from y))
    refine impossible (l:=l) (w.mono fun i p => s i p) a ?_
    intro j hj
    exact small_height l t (w.mono fun i pi => ((s i pi).1 j (by omega)).1.pos)
      (w.mono fun i pi => m i pi j hj)
  obtain ⟨d,p,h⟩ := h
  refine ⟨d,p,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨E,z,e⟩ := hn
  exact ⟨E,z,fun a q s m => e _ ⟨a,q,s,m,rfl⟩⟩

#print axioms starts
end
end SigmaCofactor
