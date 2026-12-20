import SigmaGapsRare

/-! Injectivity modulo a listed label suffices for broadness at a listed smaller scale. -/

namespace SigmaGaps
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}

lemma broad (a : Full u N) (v : Small u N plain M) (r : Tendsto M u atTop)
    (g : ∀ᶠ i in u,M i≤N i) (w : Small u N plain c) (t : ∀ᶠ i in u,P i)
    (e : ∀ i j,P i → P j → N i=N j → c i=c j → y i=y j → i=j) :
    Broad u M y := by
  intro k V b
  obtain ⟨S,h,l⟩ := listed (v.pair w) ((k+1)*2)
  by_contra z
  let Y := {i | P i ∧ M i≤N i ∧ (M i,c i)∈S (N i) ∧
    (V (M i)).card^(k+1)≤M i^k ∧ y i∈V (M i)}
  have o : ∀ᶠ i in u,y i∈V (M i) := by
    simpa only [not_not] using Ultrafilter.eventually_not.mpr z
  apply a Y (Ultrafilter.mem_coe.mp (t.and (g.and (l.and ((r.eventually b).and o)))))
  intro s
  filter_upwards [h s,eventually_gt_atTop 1] with n b₀ p
  intro T f
  apply few p b₀
  let B := fun x : ℕ × I => if (V x.1).card^(k+1)≤n^k then
    (V x.1).image fun y => (x.2,y) else ∅
  have u : ((S n).biUnion B).card ≤ (S n).card * Nat.nthRoot (k+1) (n^k) := by
    apply card_biUnion_le_card_mul
    intro x _
    unfold B
    split
    · exact card_image_le.trans ((Nat.le_nthRoot_iff (Nat.succ_ne_zero k)).mpr ‹_›)
    simp
  apply le_trans _ u
  apply card_le_card_of_injOn (fun i => (c i,y i))
  · intro i j
    obtain ⟨⟨_,i₀,i₁,i₂,i₃⟩,i₄⟩ := f i j
    rw [i₄] at i₀ i₁
    refine mem_biUnion.mpr ⟨_,i₁,?_⟩
    unfold B
    rw [ite_eq_left (i₂.trans (Nat.pow_le_pow_left i₀ _))]
    exact mem_image_of_mem _ i₃
  intro i t j s z
  exact e _ _ (f i t).1.1 (f j s).1.1 ((f i t).2.trans (f j s).2.symm)
    (Prod.mk.inj z).1 (Prod.mk.inj z).2

#print axioms broad
end
end SigmaGaps
