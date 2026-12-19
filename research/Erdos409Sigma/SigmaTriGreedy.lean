import SigmaTriSamples

/-! If no set of at most six generators captures all marked states, collect six successive fresh prime roots. -/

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

def usingEarlier (r : E) (q : I → E) (i : Step)
    (f : (j : Step) → j< i → I) :=
  insert r (Set.range fun j : Set.Iio i => q (f j.val j.property))

omit [CharZero E] in
lemma chooseSix {r : E} {q X : I → E}
    (h : ∀ B : Set E,B.Finite → B ⊆ insert r (Set.range q) → r ∈ B →
      B.ncard ≤ 6 → ∃ j,X j∈(adjoin K B).acl ∧ q j∉(adjoin K B).acl) :
    ∃ f : Step → I,∀ i,
      X (f i)∈(adjoin K (insert r ((q ∘ f) '' Set.Iio i))).acl ∧
      q (f i)∉(adjoin K (insert r ((q ∘ f) '' Set.Iio i))).acl := by
  have ex (i : Step) (f : (j : Step) → j< i → I) :
      ∃ j,X j∈(adjoin K (usingEarlier r q i f)).acl ∧
        q j∉(adjoin K (usingEarlier r q i f)).acl := by
    apply h
    · exact (Set.finite_range _).insert _
    · rintro _ (e|⟨j,rfl⟩)
      · exact .inl e
      exact .inr ⟨_,rfl⟩
    · exact .inl rfl
    apply le_trans (Set.ncard_insert_le _ _)
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]
    apply le_trans (Nat.add_le_add_right (Fintype.card_range_le _) 1)
    have d : Fintype.card (Set.Iio i) < Fintype.card Step := by
      apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      intro e
      obtain ⟨j,hj⟩ := e i
      exact (ne_of_lt j.property) hj
    change Fintype.card (Set.Iio i) < 6
    simpa only [Step,Fintype.card_fin] using d
  choose g good using ex
  have wf : WellFounded ((· < ·) : Step → Step → Prop) := wellFounded_lt
  let f : Step → I := wf.fix (C:=fun _ => I) g
  refine ⟨f,fun i => ?_⟩
  have z : f i=g i (fun j _ => f j) := wf.fix_eq g i
  rw [z,Set.image_eq_range]
  exact good i (fun j _ => f j)

#print axioms chooseSix
end
end SigmaTri
