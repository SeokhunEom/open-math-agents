import SigmaJac3Slice

/-! Changing a cofactor to a state does not change algebraic independence. -/

namespace SigmaJac3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaVolume3 (field cube Good Dual Works Rule plot dets)
open SigmaThreeMin (Step)
open SigmaLocal3 (Valid Mode input stage slope price gross score)
open SigmaCorrespondence (phi)
open SigmaBorder (High Scale Order)
open SigmaPlace (prime_nz)
open SigmaExcess (den_eq)
variable {a q r b z c t : ℕ → ℕ} {D : Fin 3 → Partial l} {X : Fin 3 → U u}
variable {x y w Y : U u} {k K : ℕ} {ε α β γ : ℝ}


open SigmaTables (insert_first)

theorem scale_triple {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero K]
    {z : Fin 3 → K} {r : K} (g : AlgebraicIndependent F z)
    (w : Transcendental (IntermediateField.adjoin F (Set.range z)) r)
    {t : Option (Fin 3) → K}
    (p : t (some 0)=z 1) (j₀ : t (some 1)=z 2)
    (e : t (some 2)=r) (v : t none=z 0*(z 1)^2) :
    AlgebraicIndependent F t := by
  have a : AlgebraicIndependent F (Sum.elim z (fun _ : Unit => r)) :=
    ai_sum_iff.mpr ⟨g,algebraicIndependent_unique_type_iff.mpr w⟩
  let j : Option (Fin 3) → Fin 3 ⊕ Unit := fun i =>
    i.elim (.inl 0) ![.inl 1,.inl 2,.inr ()]
  have h := a.comp j (by unfold j;decide : Function.Injective j)
  obtain ⟨h₁,h₂⟩ := insert_first.mp h
  let S := IntermediateField.adjoin F (Set.range (t ∘ some))
  have y : t ∘ some = ((Sum.elim z (fun _ : Unit => r)) ∘ j) ∘ some := by
    funext i
    fin_cases i
    · exact p
    · exact j₀
    exact e
  rw [←y] at h₁ h₂
  refine insert_first.mpr ⟨h₁,?_⟩
  have q : z 1 ∈ S.acl := le_acl _ (subset_adjoin F _ ⟨0,p⟩)
  have nq : z 1≠0 := g.transcendental 1 |>.ne_zero
  intro b
  have c : z 0∈S.acl := by
    rw [v] at b
    have u : z 0*(z 1)^2 ∈ S.acl := mem_acl.mpr b
    simpa only [mul_div_cancel_right₀ _ (pow_ne_zero 2 nq)] using div_mem u (pow_mem q 2)
  exact h₂ (mem_acl.mp c)

#print axioms scale_triple
end
end SigmaJac3
