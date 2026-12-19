import SigmaTriSamples

/-! Transcendence at every new index implies joint independence, starting with the initial value. -/

namespace SigmaTri
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Finset SigmaRank
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → Step → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
variable {K : Type} [Field K] [Algebra K E]

omit [CharZero E] in
theorem ordered {f : Slot → E} (t : Transcendental K (f none))
    (h : ∀ i : Step,f (some i)∉(adjoin K
      (insert (f none) ((fun j => f (some j)) '' Set.Iio i))).acl) :
    AlgebraicIndependent K f := by
  have g (s : Finset Step) : AlgebraicIndepOn K f
      (insert none (Option.some '' (s : Set Step))) := by
    induction s using Finset.induction_on_max with
    | empty =>
      rw [Finset.coe_empty,Set.image_empty,show insert none (∅ : Set Slot)={none} by ext; simp]
      exact (algebraicIndependent_singleton_iff (R:=K)
        (x:=fun i : ({none} : Set Slot) => f i) ⟨none,rfl⟩).mpr t
    | insert i s b e =>
      rw [Finset.coe_insert,Set.image_insert_eq,Set.insert_comm]
      apply e.insert
      intro a
      have sub : f '' (insert none (Option.some '' (s : Set Step))) ⊆
          insert (f none) ((fun j => f (some j)) '' Set.Iio i) := by
        rintro _ ⟨c,hc,rfl⟩
        rcases hc with rfl|⟨j,d,rfl⟩
        · exact .inl rfl
        exact .inr ⟨j,b j d,rfl⟩
      exact h i (acl_mono (adjoin.mono K _ _ sub)
        (mem_acl.mpr (isAlgebraic_adjoin_iff.mpr a)))
  apply AlgebraicIndepOn.univ.mp
  apply (g univ).mono
  rintro (_|j) _
  · exact .inl rfl
  exact .inr ⟨j,mem_univ j,rfl⟩

#print axioms ordered
end
end SigmaTri
