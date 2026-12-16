import SigmaTablesMargin

/-! Replacing a transcendental cofactor by the corresponding state preserves algebraic independence. -/

namespace SigmaTables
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
open SigmaSaving (entries Margin initial)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {Q A : ℕ → ℕ → ℕ} {m D k : ℕ}

lemma insert_first {F K : Type} [Field F] [Field K] [Algebra F K] {I : Type}
    {z : Option I → K} :
    AlgebraicIndependent F z ↔ AlgebraicIndependent F (z ∘ some) ∧
      Transcendental (IntermediateField.adjoin F (Set.range (z ∘ some))) (z none) := by
  have h : AlgebraicIndependent F (fun i : Option I => i.elim (z none) (z ∘ some)) ↔
      AlgebraicIndependent F (z ∘ some) ∧
      Transcendental (IntermediateField.adjoin F (Set.range (z ∘ some))) (z none) := by
    rw [AlgebraicIndependent.option_iff, transcendental_adjoin_iff]
  rwa [show (fun i : Option I => i.elim (z none) (z ∘ some))=z by
    funext i
    cases i <;> rfl] at h

theorem scale_first {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero K]
    {z : Bool → K} {r : K} (g : AlgebraicIndependent F z)
    (w : Transcendental (IntermediateField.adjoin F (Set.range z)) r)
    {t : Option (Fin 2) → K}
    (p : t (some 0)=z false) (e : t (some 1)=r) (v : t none=z true*(z false)^2) :
    AlgebraicIndependent F t := by
  have a : AlgebraicIndependent F (Sum.elim z (fun _ : Unit => r)) :=
    ai_sum_iff.mpr ⟨g,algebraicIndependent_unique_type_iff.mpr w⟩
  let j : Option (Fin 2) → Bool ⊕ Unit := fun i =>
    i.elim (.inl true) (fun k => if k=0 then .inl false else .inr ())
  have h := a.comp j (by unfold j;decide : Function.Injective j)
  obtain ⟨h₁,h₂⟩ := insert_first.mp h
  let S := IntermediateField.adjoin F (Set.range (t ∘ some))
  have y : t ∘ some = ((Sum.elim z (fun _ : Unit => r)) ∘ j) ∘ some := by
    funext i
    fin_cases i
    · exact p
    exact e
  rw [←y] at h₁ h₂
  refine insert_first.mpr ⟨h₁,?_⟩
  have q : z false ∈ S.acl := le_acl _ (subset_adjoin F _ ⟨0,p⟩)
  have nq : z false≠0 := g.transcendental false |>.ne_zero
  intro b
  have c : z true∈S.acl := by
    rw [v] at b
    have u : z true*(z false)^2 ∈ S.acl := mem_acl.mpr b
    simpa only [mul_div_cancel_right₀ _ (pow_ne_zero 2 nq)] using div_mem u (pow_mem q 2)
  exact h₂ (mem_acl.mp c)

#print axioms insert_first
#print axioms scale_first
end
end SigmaTables
