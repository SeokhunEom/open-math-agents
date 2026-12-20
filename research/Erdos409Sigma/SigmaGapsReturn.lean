import SigmaGapsBound

/-! The nearest later occurrence of a colour supplies disjoint intervals. -/

namespace SigmaGaps
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}

def Later (N p : ℕ → ℕ) (P : ℕ → Prop) (c : ℕ → I) (i h : ℕ) :=
  0<h ∧ ∃ j,P j ∧ N j=N i ∧ c j=c i ∧ p j=p i+h

def lag (N p : ℕ → ℕ) (P : ℕ → Prop) (c : ℕ → I) (i : ℕ) :=
  if h : ∃ k,Later N p P c i k then Nat.find h else N i

lemma ahead (w : P j) (n : N i=N j) (g : c i=c j) (t : p i<p j) :
    p i+lag N p P c i ≤ p j := by
  have h : Later N p P c i (p j-p i) := ⟨by omega,j,w,n.symm,g.symm,by omega⟩
  have v : ∃ k,Later N p P c i k := ⟨_,h⟩
  rw [lag,dite_eq_left v]
  exact (Nat.add_le_add_left (Nat.find_min' v h) _).trans (by omega)

lemma intervals (e : ∀ i j,N i=N j → p i=p j → i=j) :
    Apart N c P p (lag N p P c) := by
  intro i j a b m n z
  rcases lt_or_gt_of_ne (mt (e i j m) z) with t|t
  · exact .inl (ahead b m n t)
  exact .inr (ahead a m.symm n.symm t)

lemma occurs (h : lag N p P c i < N i) :
    Later N p P c i (lag N p P c i) := by
  unfold lag at *
  split at *
  · rename_i e
    simpa only [dite_eq_left e] using Nat.find_spec e
  exact (lt_irrefl _ h).elim

#print axioms ahead
#print axioms intervals
#print axioms occurs
end
end SigmaGaps
