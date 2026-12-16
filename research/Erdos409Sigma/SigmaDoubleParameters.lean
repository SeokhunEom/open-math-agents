import SigmaDoubleEncode

/-! Capture finitely many bounded-height parameters by independent, eventually positive integers. -/

namespace SigmaDouble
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
open SigmaUltralog (Z)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {x : U u}
variable {A : Type} {s : ℕ → A → ℕ}

theorem parameters {T : Set (U u)} (f : T.Finite) (h : ∀ x∈T,x∈small (rate_top l)) :
    ∃ (A : Type) (_ : Fintype A) (s : ℕ → A → ℕ),
      AlgebraicIndependent ℚ (Z u s) ∧ (∀ j,Z u s j∈small (rate_top l)) ∧
      (∀ᶠ n in u,∀ j,0<s n j) ∧ ∀ x∈T,x∈Hull (Z u s) := by
  let := f.fintype
  let X := fun n (j : T × Fin 3) => part (j.1.val.rep n) j.2
  obtain ⟨A,ai,b⟩ := SigmaPick.subset (Z u X)
  let s := fun n (j : A) => X n j.val
  have vi : AlgebraicIndependent ℚ (Z u s) := ai
  refine ⟨A,inferInstance,s,vi,fun j => part_small (l:=l) (h _ j.val.1.property) _,?_,?_⟩
  · apply eventually_all.mpr
    intro j
    have d : liftQ u (fun n => (s n j:ℚ)) ≠ 0 := vi.ne_zero j
    exact (mk_ne_zero.mp d).mono fun _ e => Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp e)
  intro x hx
  apply recover
  exact fun j => b (⟨x,hx⟩,j)

#print axioms parameters
end
end SigmaDouble
