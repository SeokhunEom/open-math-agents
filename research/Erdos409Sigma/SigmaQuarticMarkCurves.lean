import SigmaQuarticMarkLines

/-! Every bounded degree moving plane curve has a power saving on fourth-power starts. -/

namespace SigmaQuarticMark
noncomputable section
open Finset Polynomial Filter
open scoped Classical
open SigmaMoving (Matches Sizes OnCurve Cover)
open SigmaSkew (On Fits)
variable {Y N x q a b i j r k w z : ℕ} {P : ℚ[X]} {S : Finset (ℕ × ℕ)} {m c : ℚ}
variable {p y : ℕ × ℕ} {g : SigmaSkew.Frame}

lemma aggregate (a : Level Y) (b : ∀ z∈S,Case Y z) (c : Cover k 2 Y S) :
    S.card ≤ (2*k+1)*Y^23 := by
  obtain ⟨V,F,U,d,e,w,s,t⟩ := c
  have h : S.card ≤ V.card*Y^20+F.card*Y^20+Y^23 := by
    apply SigmaSlab.split_bound (SigmaMoving.Covered V F) (·∈U) t
    · intro T l m
      apply SigmaSlab.split_bound (fun z => z.1∈V) (fun z => ∃ P∈F,Matches P z) m
      · intro W i f
        apply SigmaArc.cover_count W V (fun z j => z.1=j) _ (fun z y => ⟨_,f z y,rfl⟩)
        exact fun j _ D r => axis a (fun _ q => b _ (l (i (r q))))
      intro W i f
      apply SigmaArc.cover_count W F (fun z P => Matches P z) _ f
      exact fun P y D r => affine a (w P y) (fun _ q => b _ (l (i (r q))))
    exact fun W _ m => (card_le_card (show W⊆U from fun _ => m _)).trans s
  apply h.trans
  have v := Nat.pow_le_pow_right a.pos (by decide : 20≤23)
  exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul d v) (Nat.mul_le_mul e v))
    (le_refl _)).trans_eq (by ring)

def inputs (N : ℕ) (P : Polynomial (ℤ[X])) :=
  let Y := Nat.nthRoot 24 N
  (range (Y^30+1) ×ˢ range (Y^30+1)).filter fun z =>
    SigmaAtlas.ZeroAt P z.1 z.2 ∧ Case Y z

theorem curves (k : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ P : Polynomial (ℤ[X]),SigmaAtlas.Bidegree k P →
      (inputs N P).card ≤ (3*k+1)*SigmaTall.limit 24 N := by
  obtain ⟨K,h⟩ := eventually_atTop.mp ((SigmaMoving.lines k).and levels)
  filter_upwards [SigmaSlab.grids,eventually_ge_atTop (K^24)] with N g t
  obtain ⟨f,a⟩ := h _ ((Nat.le_nthRoot_iff (by decide : 24≠0)).mpr t)
  intro P b
  let T := inputs N P
  have u (z) (p : z∈T) : Case (Nat.nthRoot 24 N) z := (mem_filter.mp p).2.2
  have c : OnCurve k T :=
    SigmaSlab.Bidegree.curve b (fun _ p => (mem_filter.mp p).2.1)
  refine (aggregate a u (f T ?_ c)).trans (Nat.mul_le_mul (by omega) (SigmaTall.fit g le_rfl))
  intro z p
  have v := Nat.pow_le_pow_right a.pos (by decide : 30≤42)
  exact ⟨(u z p).short.trans v,(u z p).small.trans v⟩

#print axioms aggregate
#print axioms curves
end
end SigmaQuarticMark
