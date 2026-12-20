import SigmaIndexShared

/-! Every branch charges a factor two, magnified by arbitrarily high powers with guards. -/

namespace SigmaIndex
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaMinor
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}
variable {S T : (I → ℚ) → Prop} {u v : I → ℤ} {d g : ℕ} {r t : ℚ}

open SigmaForecast (Duo)
variable {e f b c : Duo I} {L A Q : ℕ}


theorem budget {U : Finset (Duo I)}
    (s : Rich B S) (t : Rich B T) (v : ∀ z,T z → S z) (m : Both e T)
    (a : ∀ f∈U,Mark x f ∧ Feasible B L S f ∧ Shared (2*k) e f ∧ ∃ r,Ratio L e f r) :
    U.card^k * index B S ≤ index B T := by
  apply (Nat.le_div_iff_mul_le (limits s).1).mp
  have y := Nat.div_pos (Nat.le_of_dvd (limits t).1 (mono B v)) (limits s).1
  apply (Nat.pow_le_pow_left (alternatives s t v m a) k).trans
  rw [←pow_mul]
  exact count _ y.ne'

omit [DecidableEq I] in
lemma empty (e f : Duo I) : Shared 0 e f := by
  intro p h t
  exact ((by simpa using t : p<1).not_ge h.one_le).elim

theorem split (s : Rich B S) (t : Rich B T) (v : ∀ z,T z → S z) (m : Both e T)
    (w : Mark x e) (h : Mark x f) (g : Feasible B L S e) (u : Feasible B L S f)
    (j : ∃ r,Ratio L e f r) (r : e≠f) :
    2 * index B S ≤ index B T := by
  have d := alternatives (k:=0) (U:={e,f}) s t v m (x:=x) (L:=L) (by
    intro a b
    rcases mem_insert.mp b with y|y
    · subst a; exact ⟨w,g,empty _ _,_,Ratio.refl _ _⟩
    rw [mem_singleton.mp y]
    exact ⟨h,u,empty _ _,j⟩)
  rw [card_pair r] at d
  apply (Nat.le_div_iff_mul_le (limits s).1).mp
  have q : (options 0 (index B T/index B S)).card≤ index B T/index B S :=
    (card_filter_le _ _).trans (Nat.card_divisors_le_self _)
  by_contra! no
  have z := Nat.pow_le_pow_left (show (options 0 (index B T/index B S)).card≤1 by omega) 2
  exact (by decide : ¬(2:ℕ) ≤ 1^2) (d.trans z)

#print axioms budget
#print axioms empty
#print axioms split
end
end SigmaIndex
