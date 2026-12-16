import SigmaPeelHalf

/-! Iterate the halving argument to obtain a logarithmic cover with a single small exceptional set. -/

namespace SigmaPeel
noncomputable section
open Finset Filter
open scoped Classical
variable {I P : Type} {S : Finset I} {hit : P → I → Prop} {good : P → Prop}
variable {big : Finset I → Prop} {L : ℕ}

lemma Covers.trans {R T : Finset I} {V W : Finset P}
    (h : Covers good hit S R V) (e : Covers good hit R T W) :
    Covers good hit S T (V ∪ W) := by
  refine ⟨e.subset.trans h.subset,?_,?_⟩
  · intro p v
    exact (mem_union.mp v).elim (h.valid p) (e.valid p)
  intro i k
  rcases h.cover i k with r|⟨p,b,v⟩
  · exact (e.cover i r).imp_right fun ⟨p,b,v⟩ => ⟨p,mem_union_right _ b,v⟩
  exact .inr ⟨p,mem_union_left _ b,v⟩

lemma rounds (lp : 0 < L) (h : Captures big good hit L S) (t : ℕ) (c : S.card < 2^t) :
    ∃ R V,Covers good hit S R V ∧ V.card ≤ L*t ∧ ¬big R := by
  induction t generalizing S with
  | zero =>
    refine ⟨S,∅,empty ..,Nat.zero_le _,?_⟩
    intro b
    obtain ⟨p,_,w⟩ := h S Subset.rfl b
    rw [show S=∅ by simpa using c] at w
    simp at w
  | succ t ih =>
    obtain ⟨T,V,d,f,w⟩ := step h L
    rcases w with b|l
    · exact ⟨T,V,d,f.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),b⟩
    rw [← two_mul,mul_comm 2 L,mul_assoc] at l
    have u := Nat.le_of_mul_le_mul_left l lp
    rw [pow_succ] at c
    obtain ⟨R,W,e,g,b⟩ := ih (S:=T) (fun U k => h U (k.trans d.subset)) (by omega)
    exact ⟨R,V ∪ W,d.trans e,(card_union_le ..).trans
      ((Nat.add_le_add f g).trans_eq (by rw [Nat.mul_succ,add_comm])),b⟩

theorem cover (lp : 0 < L) (h : Captures big good hit L S) :
    ∃ R V,Covers good hit S R V ∧ V.card ≤ L*(Nat.log 2 S.card+1) ∧ ¬big R :=
  rounds lp h _ (Nat.lt_pow_succ_log_self (by decide) _)

#print axioms Covers.trans
#print axioms rounds
#print axioms cover
end
end SigmaPeel
