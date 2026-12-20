import SigmaMinorWitness

/-! Table independence makes any listed test support the full rank of the box. -/

namespace SigmaMinor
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
open SigmaTables (Broad constants plain atIndex)
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
open SigmaProbes (sample lift lift_sample form_lift)
open SigmaCoarse
variable [DecidableEq I] {B : ℕ → ℕ} {X F : ℕ → I → ℚ}

theorem rich (h : LinearIndependent (Tables l) (lift u X))
    (b : Small u N plain B) (g : ∀ᶠ i in u,Bounded (B i) (X i))
    (P : ℕ → (I → ℚ) → Prop) (v : Small u N plain P) (s : ∀ᶠ i in u,P i (X i)) :
    ∀ᶠ i in u,Rich (B i) (P i) := by
  by_contra no
  have pick (t : ℕ × ((I → ℚ) → Prop)) :
      ∃ b : I → ℚ,¬Rich t.1 t.2 → b≠0 ∧ ∀ x,Bounded t.1 x → t.2 x → form b x=0 := by
    by_cases y : Rich t.1 t.2
    · exact ⟨0,fun h => (h y).elim⟩
    obtain ⟨b,a⟩ := (witness t.1 t.2).resolve_left y
    exact ⟨b,fun _ => a⟩
  choose f e using pick
  let a i := f (B i,P i)
  have c : Small u N plain a := (b.pair v).map f
  have w : ∀ᶠ i in u,a i≠0 ∧ form (a i) (X i)=0 := by
    filter_upwards [Ultrafilter.eventually_not.mpr no,g,s] with i r d t
    exact ⟨(e _ r).1,(e _ r).2 _ d t⟩
  have z : lift u a=0 := by
    apply SigmaProbes.determined h (SigmaProbes.tables l c) (fun _ => zero_mem _)
    rw [form_lift,mk_eq_zero.mpr (w.mono fun _ t => t.2)]
    simp [form]
  have t (j) : ∀ᶠ i in u,a i j=0 := mk_eq_zero.mp (congrFun z j)
  exact (w.and (eventually_all.mpr t)).exists.elim fun i ⟨r,y⟩ => r.1 (funext y)

#print axioms rich
end
end SigmaMinor
