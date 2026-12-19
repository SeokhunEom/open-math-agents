import SigmaTallLayout

/-! Ordered choices yield successive algebraic independence over the constant field. -/

namespace SigmaTall
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cubic slope disc nextVal vanish common simple invariant invariant_pos invariant_size
  cast_cubic cast_slope cast_cross cast_next ord_strict unit_of unit_nat fee_bound ld at_fixed next_diff
  ld_div ld_pow diff_cubic diff_disc profit ord_prod select_bound)
open Finset
variable {width : ℕ}
open SigmaTri (cl prior contained zero shared)

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → (Step width) → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
variable {K : Type} [Field K] [Algebra K E]

omit [CharZero E] in
theorem ordered {f : (Slot width) → E} (t : Transcendental K (f none))
    (h : ∀ i : (Step width),f (some i)∉(adjoin K
      (insert (f none) ((fun j => f (some j)) '' Set.Iio i))).acl) :
    AlgebraicIndependent K f := by
  have g (s : Finset (Step width)) : AlgebraicIndepOn K f
      (insert none (Option.some '' (s : Set (Step width)))) := by
    induction s using Finset.induction_on_max with
    | empty =>
      rw [Finset.coe_empty,Set.image_empty,show insert none (∅ : Set (Slot width))={none} by ext; simp]
      exact (algebraicIndependent_singleton_iff (R:=K)
        (x:=fun i : ({none} : Set (Slot width)) => f i) ⟨none,rfl⟩).mpr t
    | insert i s b e =>
      rw [Finset.coe_insert,Set.image_insert_eq,Set.insert_comm]
      apply e.insert
      intro a
      have sub : f '' (insert none (Option.some '' (s : Set (Step width)))) ⊆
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
end

section
open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → (Step width) → ℕ}
variable {L : ℕ → ℕ} {T : Set (U u)}
variable {K : Type} [Field K] [Algebra K E]

def usingEarlier (r : E) (q : I → E) (i : (Step width))
    (f : (j : (Step width)) → j< i → I) :=
  insert r (Set.range fun j : Set.Iio i => q (f j.val j.property))

omit [CharZero E] in
lemma choose_steps {r : E} {q X : I → E}
    (h : ∀ B : Set E,B.Finite → B ⊆ insert r (Set.range q) → r ∈ B →
      B.ncard ≤ (width+1) → ∃ j,X j∈(adjoin K B).acl ∧ q j∉(adjoin K B).acl) :
    ∃ f : (Step width) → I,∀ i,
      X (f i)∈(adjoin K (insert r ((q ∘ f) '' Set.Iio i))).acl ∧
      q (f i)∉(adjoin K (insert r ((q ∘ f) '' Set.Iio i))).acl := by
  have ex (i : (Step width)) (f : (j : (Step width)) → j< i → I) :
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
    have d : Fintype.card (Set.Iio i) < Fintype.card (Step width) := by
      apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      intro e
      obtain ⟨j,hj⟩ := e i
      exact (ne_of_lt j.property) hj
    change Fintype.card (Set.Iio i) < (width+1)
    simpa only [Step,Fintype.card_fin] using d
  choose g good using ex
  have wf : WellFounded ((· < ·) : (Step width) → (Step width) → Prop) := wellFounded_lt
  let f : (Step width) → I := wf.fix (C:=fun _ => I) g
  refine ⟨f,fun i => ?_⟩
  have z : f i=g i (fun j _ => f j) := wf.fix_eq g i
  rw [z,Set.image_eq_range]
  exact good i (fun j _ => f j)
end

#print axioms ordered
#print axioms choose_steps
end
end SigmaTall
