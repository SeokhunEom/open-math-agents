import SigmaCrossBand

/-! Collect all permissible partners of a fixed input prime across the bands. -/

namespace SigmaCross
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Next Chain)
open SigmaTall (limit limit_spec high high_spec high_le)
variable {e d m n N M i j a q r b B x z h : ℕ}
variable {A Q : ℕ → ℕ} {S T : Finset ℕ}

def band (N e z M : ℕ) (f : Bool) :=
  (range (N^3+1)).filter fun x => Pass N M e z x f

def partners (N e z B : ℕ) (f : Bool) :=
  (range (4*e)).biUnion fun i => band N e z (N*B^i) f

lemma partners_bound (v : 0<e) (p : 0<N) (s : 2≤B) (u : Bands N e) (z : ℕ) (f : Bool) :
    (partners N e z B f).card ≤ 8*e*limit (2*e) N := by
  apply le_trans (b:= (range (4*e)).card*(2*limit (2*e) N))
  · apply card_biUnion_le_card_mul
    intro i _
    apply strip v p u (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0<B) i)) f z
    exact fun x k => (mem_filter.mp k).2
  rw [card_range]
  exact le_of_eq (by ring)

lemma captured (v : 0<e) (p : 0<N) (s : 2≤B) (t : B^(2*e)≤N) (k : N≤B^(4*e))
    (f : Bool) (g : SigmaThreeMin.Step N (oriented f z x).1 (oriented f z x).2 r b)
    (w : x^e≤N^(e-1)*r^e) : x∈partners N e z B f := by
  obtain ⟨i,m,a,h⟩ := cover_ratio k g.dst.lq g.dst.base
  have l := (Nat.le_mul_of_pos_right N (pow_pos (by omega : 0<B) i))
  refine mem_biUnion.mpr ⟨i,m,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),
    quotient v p (p.trans_le l) t h w,_,_,g,a⟩⟩
  cases f
  · exact g.src.other
  exact g.src.base.trans (Nat.pow_le_pow_right p (by decide : 2≤3))

#print axioms partners_bound
#print axioms captured
end
end SigmaCross
