import SigmaExcludeImpossible

/-! Pack disjoint intervals with listed labels into a product of two finite sets. -/

namespace SigmaGaps
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}

def Apart (N : ℕ → ℕ) (c : ℕ → I) (P : ℕ → Prop) (y b : ℕ → ℕ) :=
  ∀ i j,P i → P j → N i=N j → c i=c j → i≠j →
    y i+b i≤y j ∨ y j+b j≤y i

lemma pack (v : Apart N c P y b) {T : Finset ℕ} {S : Finset I}
    (h : ∀ i∈T,P i ∧ N i=n ∧ c i∈S ∧ y i<C*n ∧ m≤b i) (a : m≤n+1) :
    T.card*m ≤ S.card*((C+1)*n) := by
  have w : (T ×ˢ range m).card ≤ (S ×ˢ range ((C+1)*n)).card := by
    apply card_le_card_of_injOn (fun t => (c t.1,y t.1+t.2))
    · rintro ⟨i,j⟩ e
      obtain ⟨hi,hj⟩ := mem_product.mp e
      obtain ⟨_,_,r,g,_⟩ := h _ hi
      refine mem_product.mpr ⟨r,mem_range.mpr ?_⟩
      have := mem_range.mp hj
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_of_lt_of_le g (by omega)
    rintro ⟨i,a⟩ ea ⟨j,d⟩ ed e
    obtain ⟨hi,ha⟩ := mem_product.mp ea
    obtain ⟨hj,hd⟩ := mem_product.mp ed
    obtain ⟨p,r,_,_,t⟩ := h _ hi
    obtain ⟨q,s,_,_,w⟩ := h _ hj
    obtain ⟨u,g⟩ := Prod.mk.inj e
    have f := (mem_range.mp ha).trans_le t
    have k := (mem_range.mp hd).trans_le w
    change a < b i at f
    change d < b j at k
    change y i+a=y j+d at g
    by_cases b : i=j
    · subst j
      exact Prod.ext rfl (Nat.add_left_cancel g)
    rcases v i j p q (r.trans s.symm) u b with e|e <;> omega
  simpa only [card_product,card_range] using w

#print axioms pack
end
end SigmaGaps
