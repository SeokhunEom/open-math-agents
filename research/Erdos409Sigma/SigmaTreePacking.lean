import SigmaTreeGrow

/-! Bound the weighted size of any guarded antichain by a single determinant. -/

namespace SigmaTree
noncomputable section
open Filter Finset SigmaProbes SigmaMinor SigmaIndex
open SigmaForecast (Duo)
open scoped Classical
variable {p n m j k i a b h : ℕ} {I : Type}
variable {D E F : ℕ → Duo I} {M : Model I}
variable [Fintype I]
variable {α β : Type} {S U : Finset α} {x y : α}
variable {z : α → ℕ → Duo I} {len : α → ℕ}

theorem Family.pack (w : Family M k S z len) (g : Block j S z len)
    (b : x∈S) (v : ∀ y∈S,len y≤ j+n) :
    S.card^k * M.weight (z x) j ≤ cap I M.box := by
  induction n generalizing S j x with
  | zero =>
    rw [w.stop g b (v _ b),card_singleton,one_pow,one_mul]
    exact ((w.path _ b).take (g.1 _ b)).limit.2
  | succ n ih =>
    by_cases a : ∀ y∈S,j< len y
    · obtain ⟨y,h,U,e,t,m,q⟩ := popular ⟨x,b⟩ (fun u => z u j)
      have r := ih (w.sub t) (g.next a t m) e
        (fun u d => by have := v u (t d);omega)
      rw [(g.2 _ b _ h).weight M]
      apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left q k)).trans
      rw [mul_pow,mul_assoc]
      convert! (Nat.mul_le_mul_left _ (w.grow g a h)).trans r using 1
      congr 5
      exact Subsingleton.elim _ _
    push Not at a
    obtain ⟨y,h,t⟩ := a
    rw [w.stop g h t,card_singleton,one_pow,one_mul]
    exact ((w.path _ b).take (g.1 _ b)).limit.2

theorem Family.bound (w : Family M k S z len) (b : x∈S) :
    S.card^k ≤ cap I M.box := by
  have g : Block 0 S z len :=
    ⟨fun _ _ => Nat.zero_le _,fun _ _ _ _ _ a => (Nat.not_lt_zero _ a).elim⟩
  have e := w.pack g b (n:=S.sup len) (by
    intro y t
    rw [zero_add]
    exact le_sup t)
  exact (Nat.le_mul_of_pos_right _ ((w.path _ b).take (Nat.zero_le _)).limit.1).trans e

#print axioms Family.pack
#print axioms Family.bound
end
end SigmaTree
