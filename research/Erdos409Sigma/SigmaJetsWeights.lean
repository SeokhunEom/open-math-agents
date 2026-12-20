import SigmaJetsSeparate

/-! A shift in the Taylor parameter separates two finite ranges of derivatives. -/

namespace SigmaJets
noncomputable section
open Filter Finset Module OAI.NumberTheory.Transcendence.Fields
open scoped Classical
variable {L : Type} [Field L] [CharZero L] {K : Subfield L} {I : Type} [Fintype I]
variable {z : I → L} {x y : L} {n m : ℕ}

def buckets (m n : ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter fun v => m*v.1+v.2=n

lemma bucket {i : ℕ × ℕ} (p : 0< m) :
    i∈buckets m n ↔ m*i.1+i.2=n := by
  simp only [buckets,mem_filter,mem_product,mem_range]
  have h : i.1 ≤ m*i.1 := Nat.le_mul_of_pos_left _ p
  omega

lemma early (h : n< m) : buckets m n={(0,n)} := by
  ext i
  rw [bucket (by omega),mem_singleton]
  constructor
  · intro a
    have : i.1=0 := by
      by_contra w
      have r : m≤ m*i.1 := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero w)
      omega
    apply Prod.ext
    · exact this
    · simpa [this] using a
  · rintro rfl
    simp

lemma late (h : n< m) : buckets m (m+n)={(1,n),(0,m+n)} := by
  ext i
  rw [bucket (by omega),mem_insert,mem_singleton]
  constructor
  · intro a
    have z : i.1≤1 := by
      by_contra w
      have r := Nat.mul_le_mul_left m (show 2≤ i.1 by omega)
      omega
    rcases Nat.eq_zero_or_pos i.1 with t|t
    · exact Or.inr (Prod.ext t (by simpa [t] using a))
    · have e : i.1=1 := by omega
      exact Or.inl (Prod.ext e (by simpa [e] using a))
  · rintro (rfl|rfl) <;> simp

#print axioms bucket
#print axioms early
#print axioms late
end
end SigmaJets
