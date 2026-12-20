import SigmaTreeGroup

/-! Bound every sibling set by the index jump of each child. -/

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

theorem Family.grow (w : Family M k S z len) (g : Block j S z len)
    (v : ∀ x∈S,j< len x) (b : x∈S) :
    (S.image (fun a => z a j)).card^k * M.weight (z x) j≤ M.weight (z x) (j+1) := by
  have t := w.path x b
  apply SigmaIndex.budget (L:=M.low) (x:=M.mark) (t.take (g.1 _ b)).rich
    (t.take (v _ b)).rich (trunc _ (Nat.le_succ _)) (both (z x) j)
  intro f h
  obtain ⟨y,r,rfl⟩ := mem_image.mp h
  have a := w.path y r
  have m := g.2 x b y r
  have e := a.good j (v _ r)
  rw [←m.keep_eq] at e
  exact ⟨a.mark j (v _ r),e,w.shared _ b _ r _ (v _ b) (v _ r),
    pair t a m (v _ b) (v _ r)⟩

lemma Family.stop (w : Family M k S z len) (g : Block j S z len)
    (b : x∈S) (h : len x≤ j) : S={x} := by
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨b,?_⟩
  intro y a
  exact w.diff y a x b ((g.2 y a x b).shrink ((min_le_right _ _).trans h))

#print axioms Family.grow
#print axioms Family.stop
end
end SigmaTree
