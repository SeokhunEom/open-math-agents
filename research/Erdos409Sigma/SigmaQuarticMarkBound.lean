import SigmaQuarticMarkUnion

/-! An affine line with short slope data has at most Y^20 marked fourth-power inputs at threshold Y^24. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial
open scoped Classical
variable {u v A T d : ℤ} {F G H B D : ℤ[X]}
local notation "Z₂" => ZMod 2
open Finset
variable {Y N q : ℕ} {K : Type} [Field K]
open SigmaPolyGraph (Mark Separate)
variable {i b r s z k : ℕ} {S : Finset ℕ}

theorem bound (l : Line A T u v) (m : Level Y) (a : u.natAbs≤ Y^12) (b : v.natAbs≤ Y^12)
    (h : ∀ i∈S,Ticket Y u (row A T u v) i) : S.card≤ Y^20 := by
  obtain ⟨D,B,e,g⟩ := split _ (row_ne l)
  have f : B ∣ row A T u v := ⟨D^2,e.trans (mul_comm ..)⟩
  have j : D ∣ row A T u v := (dvd_pow_self D (by decide : 2≠0)).trans ⟨B,e⟩
  have c := row_survives l (a.trans (Nat.pow_le_pow_right m.pos (by decide : 12≤24)))
  let R (G : ℤ[X]) := S.filter (Hit Y G)
  let V := S.filter (Extra Y u B D)
  have w (G : ℤ[X]) (i : G ∣ row A T u v) (y : Separate G (derivative G)) :
      (R G).card≤ Y^6*(Y^6+1) :=
    hits m (c.divides i) y ((natDegree_le_of_dvd i (row_ne l)).trans (row_deg ..))
      (fun _ k => (mem_filter.mp k).2)
  have r : S⊆(R B ∪ R D) ∪ V := by
    intro i k
    rcases classify l m a e (h _ k) with z|z|z
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨k,z⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨k,z⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨k,z⟩)
  apply (card_le_card r).trans
  apply (card_union_le ..).trans
  refine le_trans (Nat.add_le_add ((card_union_le ..).trans
    (Nat.add_le_add (w B f g) (w D j (base_simple l e)))) ?_) (save m)
  exact extras l m a b e (S:=V) (fun _ k => (mem_filter.mp k).2)

lemma levels : ∀ᶠ Y : ℕ in Filter.atTop,Level Y := by
  obtain ⟨L,h⟩ := one 5 (16+5*5) 4 (by decide)
  filter_upwards [Filter.eventually_ge_atTop L,Filter.eventually_ge_atTop 5] with Y t g
  exact ⟨g,h _ (t.trans (Nat.le_self_pow (by decide : 24≠0) _))⟩

#print axioms bound
#print axioms levels
end
end SigmaQuarticMark
