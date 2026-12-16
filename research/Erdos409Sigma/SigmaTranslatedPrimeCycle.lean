import SigmaTranslatedPrimeGain

/-! A translated cycle with increasing initial state has positive coordinate degrees at every phase. -/

namespace SigmaTranslatedPrime
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

structure Cycle (p : ℕ) (A Q : ℕ → ℚ[X]) : Prop where
  pos : 0<p
  big : ∀ i < p,Large p (A i) ∧ Large p (Q i)
  rule : ∀ i < p,state (A (i+1)) (Q (i+1))+1=(A i+1)*phi (Q i)
  back : state (A p) (Q p)=taylor 1 (state (A 0) (Q 0))
  active : 0 < (state (A 0) (Q 0)).natDegree

def weight (A Q : ℕ → ℚ[X]) (i : ℕ) := |(state (A i) (Q i)).leadingCoeff|

lemma Cycle.equal_degree (g : Cycle p A Q) (i : ℕ) (h : i≤p) :
    (state (A i) (Q i)).natDegree=(state (A 0) (Q 0)).natDegree := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨a,b⟩ := g.big i h
    have t := ih (by omega)
    exact (gain a b (by rw [t];exact g.active) (g.rule i h)).1.trans t

lemma Cycle.degrees (g : Cycle p A Q) (h : i < p) :
    0 < (A i).natDegree ∧ 0 < (Q i).natDegree := by
  have t (j : ℕ) (v : j < p) :=
    (gain (g.big j v).1 (g.big j v).2
      (by rw [g.equal_degree j v.le];exact g.active) (g.rule j v)).2
  have m (j k : ℕ) (s : j ≤ k) (r : k ≤ p) : weight A Q j ≤ weight A Q k := by
    induction k, s using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (ih (by omega)).trans (t k r).1
  have w : weight A Q p = weight A Q 0 := by
    rw [weight,weight,g.back,leadingCoeff_taylor]
  apply (t i h).2
  exact le_antisymm (((m (i+1) p h le_rfl).trans_eq w).trans (m 0 i (by omega) h.le)) (t i h).1

#print axioms Cycle.equal_degree
#print axioms Cycle.degrees
end
end SigmaTranslatedPrime
