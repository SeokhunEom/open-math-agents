import SigmaSavingFour

/-! Repeated positive-proportion capture either leaves a small exception or halves the set after a bounded number of choices. -/

namespace SigmaPeel
noncomputable section
open Finset Filter
open scoped Classical
variable {I P : Type} {S : Finset I} {hit : P → I → Prop} {good : P → Prop}
variable {big : Finset I → Prop} {L : ℕ}

def Captures (big : Finset I → Prop) (good : P → Prop) (hit : P → I → Prop)
    (L : ℕ) (S : Finset I) :=
  ∀ T ⊆ S,big T → ∃ p,good p ∧ T.card < L * (T.filter (hit p)).card

structure Covers (good : P → Prop) (hit : P → I → Prop)
    (S R : Finset I) (V : Finset P) : Prop where
  subset : R ⊆ S
  valid : ∀ p ∈ V,good p
  cover : ∀ i ∈ S,i ∈ R ∨ ∃ p ∈ V,hit p i

lemma empty (good : P → Prop) (hit : P → I → Prop) (S : Finset I) : Covers good hit S S ∅ :=
  ⟨Subset.rfl,by simp,fun _ h => .inl h⟩

lemma step (h : Captures big good hit L S) (t : ℕ) :
    ∃ R V,Covers good hit S R V ∧ V.card ≤ t ∧
      (¬big R ∨ (t+L)*R.card ≤ L*S.card) := by
  induction t generalizing S with
  | zero =>
    exact ⟨S,∅,empty ..,le_rfl,.inr (by rw [zero_add])⟩
  | succ t ih =>
    by_cases b : big S
    · obtain ⟨p,hp,d⟩ := h S Subset.rfl b
      let T := S.filter fun i => ¬hit p i
      have sub : T ⊆ S := filter_subset ..
      obtain ⟨R,V,c,v,w⟩ := ih (S:=T) (fun U l => h U (l.trans sub))
      refine ⟨R,insert p V,⟨c.subset.trans sub,?_,?_⟩,
        (card_insert_le ..).trans (Nat.succ_le_succ v),?_⟩
      · intro q k
        rcases mem_insert.mp k with rfl|k
        · exact hp
        exact c.valid q k
      · intro i k
        by_cases f : hit p i
        · exact .inr ⟨p,mem_insert_self ..,f⟩
        rcases c.cover i (mem_filter.mpr ⟨k,f⟩) with r|⟨q,g,z⟩
        · exact .inl r
        exact .inr ⟨q,mem_insert_of_mem g,z⟩
      exact w.imp_right fun l => by
        have k : L*(S.filter (hit p)).card+L*T.card=L*S.card := by
          rw [←mul_add,card_filter_add_card_filter_not]
        have s := card_le_card (c.subset.trans sub)
        rw [show t.succ+L=t+L+1 by omega,add_mul,one_mul]
        omega
    exact ⟨S,∅,empty ..,Nat.zero_le _,.inl b⟩

#print axioms empty
#print axioms step
end
end SigmaPeel
