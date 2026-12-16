import SigmaPickCopies

/-! Choose independent coordinates among a fixed finite set of auxiliary parameters. -/

namespace SigmaPick
noncomputable section
open Finset Filter MvPolynomial
open scoped Classical
variable {u : Ultrafilter ℕ} {T : ℕ → Type} {H A : Type}
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog SigmaVojta
open SigmaPaint (Sparse point)
open SigmaVolumeModel SigmaRelativeBudget
variable {R E : Type} [Field E] [CharZero E]

theorem subset [Finite R] (f : R → E) :
    ∃ S : Set R, AlgebraicIndependent ℚ (fun i : S => f i) ∧
      ∀ i, f i ∈ Hull (fun i : S => f i) := by
  let B : Set (Set R) := {S | AlgebraicIndependent ℚ (fun i : S => f i)}
  have t : (∅ : Set R) ∈ B := algebraicIndependent_empty_type
  obtain ⟨S,h,g⟩ := B.toFinite.exists_maximal ⟨∅,t⟩
  refine ⟨S,h,?_⟩
  intro i
  by_contra w
  have out : i ∉ S := fun hi => w (axis (fun j : S => f j) ⟨i,hi⟩)
  have b := grows (x:=fun j : S => f j) h w
  let c : ↥(insert i S) → S ⊕ Unit :=
    fun j => if e : j.val ∈ S then .inl ⟨j.val,e⟩ else .inr ()
  have eq : ∀ j : ↥(insert i S), j.val ∉ S → j.val = i := by
    intro j n
    exact (Set.mem_insert_iff.mp j.property).resolve_right n
  have inj : Function.Injective c := by
    apply Function.Injective.of_comp (f:=Sum.elim (fun j : S => j.val) (fun _ : Unit => i))
    have l : Sum.elim (fun j : S => j.val) (fun _ : Unit => i) ∘ c = Subtype.val := by
      funext j
      simp only [Function.comp_apply,c]
      split
      · rfl
      · exact (eq j (by assumption)).symm
    rw [l]
    exact Subtype.val_injective
  have r : insert i S ∈ B := by
    change AlgebraicIndependent ℚ (fun j : ↥(insert i S) => f j)
    convert! b.comp c inj using 1
    funext j
    simp only [Function.comp_apply,c]
    split
    · rfl
    · exact congrArg f (eq j (by assumption))
  exact out (g r (Set.subset_insert i S) (Set.mem_insert i S))

#print axioms subset
end
end SigmaPick
