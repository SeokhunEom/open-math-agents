import SigmaCrossPartnerList

/-! A short list of minima gives a power saving under the adjacent cofactor bound. -/

namespace SigmaCross
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Next Chain)
open SigmaTall (limit limit_spec high high_spec high_le)
variable {e d m n N M i j a q r b B x z h : ℕ}
variable {A Q : ℕ → ℕ} {S T : Finset ℕ}

lemma minima (v : 24≤e) (w : d<e) (n : ℕ) :
    ∀ᶠ N in atTop,∀ V : Finset ℕ,∀ m : ℕ,m^(32*e)≤N → V.card ≤ m*(2*n) →
      ∃ E : Finset (ℕ × ℕ),E.card^(32*e)≤N^(32*e-1) ∧
        ∀ q a r b,Edge d e N q a r b → min q a∈V → (q,a)∈E := by
  obtain ⟨L,g⟩ := SigmaSieve.fibres (16*e) (by omega)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (2^(2*e)),
    eventually_ge_atTop ((3*(2*n*(16*e))+1)^(32*e)),eventually_gt_atTop 0]
    with N l t c p
  obtain ⟨B,o,i,j⟩ := select_ratio (by omega : 0<e) t
  intro V m r h
  refine ⟨V.biUnion (arms e N B),?_,fun q a x y b s =>
    mem_biUnion.mpr ⟨_,s,arms_mem w p o i j b⟩⟩
  rw [show 32*e=16*(2*e) by omega] at r c ⊢
  apply SigmaTall.absorb (by omega) p r c
  apply (card_biUnion_le_card_mul _ _ _ (fun x _ =>
    arms_bound (by omega : 0<e) p o (g N l) x)).trans
  apply (Nat.mul_le_mul_right _ h).trans
  rw [←mul_assoc,mul_assoc m (2*n),←mul_assoc m (3*(2*n*(16*e))+1)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

#print axioms minima
end
end SigmaCross
