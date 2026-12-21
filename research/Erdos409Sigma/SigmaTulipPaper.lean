import SigmaIrisPaper

/-! Countably many rules suffice for a finite-rank closure. -/

/-! Any finite selection from an increasing sequence of sets appears by a common stage. -/

namespace SigmaTulip
noncomputable section
open scoped Classical
variable {L I : Type} {C : Set L → Set L} {X : I → L} {Y : I → Set L}
variable {A B : Set L}

lemma common {s : ℕ → Set L} (m : Monotone s) (a : A.Finite) (h : A⊆⋃ i,s i) :
    ∃ n,A⊆s n := by
  induction A,a using Set.Finite.induction_on with
  | empty => exact ⟨0,Set.empty_subset _⟩
  | @insert x T _ _ ih =>
    obtain ⟨n,e⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) h)
    obtain ⟨j,t⟩ := Set.mem_iUnion.mp (h (Set.mem_insert x T))
    exact ⟨max n j,Set.insert_subset (m (le_max_right _ _) t)
      (e.trans (m (le_max_left _ _)))⟩

structure Hull (C : Set L → Set L) : Prop where
  extensive : ∀ A,A ⊆ C A
  monotone : Monotone C
  closed : ∀ A,C (C A)⊆ C A
  prune : ∀ A B,B.Finite → A ⊆ C B → ∃ T,T.Finite ∧ T⊆A ∧ A⊆C T

lemma Hull.stops (v : Hull C) {s : ℕ → Set L} (m : Monotone s)
    (b : B.Finite) (h : ∀ i,s i⊆ C B) :
    ∃ n,s (n+1)⊆C (s n) := by
  obtain ⟨T,f,p,e⟩ := v.prune (⋃ i,s i) B b (Set.iUnion_subset h)
  obtain ⟨n,r⟩ := common m f p
  exact ⟨n,(Set.subset_iUnion s (n+1)).trans (e.trans (v.monotone r))⟩

#print axioms common
#print axioms Hull
#print axioms Hull.stops
end
end SigmaTulip

/-! Countable tests suffice for a finite set of generators closed under an arbitrary family of rules. -/

namespace SigmaTulip
noncomputable section
open scoped Classical
variable {L I : Type} {C : Set L → Set L} {X : I → L} {Y : I → Set L}
variable {A B : Set L}

theorem rules (v : Hull C)
    (h : ∀ f : ℕ → I,∃ B : Set L,B.Finite ∧ ∀ i,X (f i)∈C B → Y (f i)⊆C B) :
    ∃ B : Set L,B.Finite ∧ ∀ i,X i∈C B → Y i⊆C B := by
  by_contra a
  let Q := {T : Set L // T.Finite}
  have bad (T : Q) : ∃ i,∃ z : L,X i∈C T.val ∧ z∈Y i ∧ z∉C T.val := by
    by_contra! w
    exact a ⟨T.val,T.property,fun i k z b => w i z k b⟩
  choose f z t using bad
  let r : ℕ → Q := Nat.rec ⟨∅,Set.finite_empty⟩ fun _ V =>
    ⟨insert (z V) V.val,V.property.insert _⟩
  let s := fun i => (r i).val
  have step (i : ℕ) : s (i+1)=insert (z (r i)) (s i) := rfl
  have m : Monotone s := monotone_nat_of_le_succ fun i => by
    rw [step]
    exact Set.subset_insert _ _
  obtain ⟨B,b,g⟩ := h (f ∘ r)
  have e (i : ℕ) : s i⊆ C B := by
    induction i with
    | zero => exact Set.empty_subset _
    | succ i ih =>
      rw [step]
      exact Set.insert_subset (g i (v.closed B (v.monotone ih (t (r i)).1)) (t (r i)).2.1) ih
  obtain ⟨i,u⟩ := v.stops m b e
  rw [step] at u
  exact (t (r i)).2.2 (u (Set.mem_insert _ _))

#print axioms rules
end
end SigmaTulip

/-! A single finite-rank field handles any subpower offset whenever it knows the input. -/

namespace SigmaTulip
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Sample All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField
open SigmaQuint (Offset)
open SigmaIris (current after outputs seed)
open SigmaBay (origin)
open SigmaLotus (Narrow)
variable {u : Ultrafilter ℕ} {V H K p x m : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T S : Set (U u)}

lemma hull (S : Set (U u)) : Hull (fun T => (cl (S∪T) : Set (U u))) := by
  refine ⟨fun _ _ h => le_acl _ (subset_adjoin ℚ _ (.inr h)),?_,?_,?_⟩
  · intro A B h
    exact fun _ e => acl_mono (adjoin.mono ℚ _ _
      (Set.union_subset_union (Set.Subset.refl S) h)) e
  · intro A
    have r : adjoin ℚ (S∪(cl (S∪A) : Set (U u))) ≤ cl (S∪A) := by
      apply adjoin_le_iff.mpr
      rintro _ (k|k)
      · exact le_acl _ (subset_adjoin ℚ _ (.inl k))
      exact k
    have w := acl_mono r
    rw [cl,acl_acl] at w
    exact fun _ h => w h
  exact fun _ _ t h => SigmaHarbor.prune t h

theorem universal (s : Sample u x V H K p) (miss : ∀ i,¬Squarefree (x i)) :
    ∃ T : Set (U u),T.Finite ∧ ∀ j : Offset u V,
      N u (current x p j.val)∈cl (seed s.top x p ∪ T) →
      outputs u x p j.val ⊆ (cl (seed s.top x p ∪ T) : Set (U u)) :=
  rules (X:=fun j : Offset u V => N u (current x p j.val))
    (Y:=fun j => outputs u x p j.val) (hull (seed s.top x p)) (SigmaIris.countable s miss)

#print axioms hull
#print axioms universal
end
end SigmaTulip
