import SigmaCrossPartners

/-! A list of small coordinates leads to a uniformly bounded list of prime pairs. -/

namespace SigmaCross
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Next Chain)
open SigmaTall (limit limit_spec high high_spec high_le)
variable {e d m n N M i j a q r b B x z h : ℕ}
variable {A Q : ℕ → ℕ} {S T : Finset ℕ}

def arms (e N B z : ℕ) :=
  ((partners N e z B false).image fun x => (z,x)) ∪
  ((partners N e z B true).image fun x => (x,z))

lemma arms_bound (v : 0<e) (p : 0<N) (l : 2≤B) (u : Bands N e) (z : ℕ) :
    (arms e N B z).card ≤ 16*e*limit (2*e) N := by
  apply (card_union_le _ _).trans
  have a := card_image_le (s:=partners N e z B false) (f:=fun x => (z,x))
  have b := card_image_le (s:=partners N e z B true) (f:=fun x => (x,z))
  have k := a.trans (partners_bound v p l u z false)
  have t := b.trans (partners_bound v p l u z true)
  exact (Nat.add_le_add k t).trans_eq (by ring)

lemma arms_mem (w : d<e) (p : 0<N) (l : 2≤B) (t : B^(2*e)≤N) (k : N≤B^(4*e))
    (h : Edge d e N q a r b) : (q,a)∈arms e N B (min q a) := by
  have v : 0<e := by omega
  rcases le_total q a with i|i
  · rw [min_eq_left i]
    exact mem_union_left _ (mem_image.mpr ⟨a,captured v p l t k false
      (z:=q) (x:=a) h.1 (h.variable w).1,rfl⟩)
  rw [min_eq_right i]
  exact mem_union_right _ (mem_image.mpr ⟨q,captured v p l t k true
    (z:=a) (x:=q) h.1 (h.variable w).2,rfl⟩)

#print axioms arms_bound
#print axioms arms_mem
end
end SigmaCross
