import SigmaTreePaths

/-! Preserve feasibility and monotone indices on shorter prefixes. -/

namespace SigmaTree
noncomputable section
open Filter Finset SigmaProbes SigmaMinor SigmaIndex
open SigmaForecast (Duo)
open scoped Classical
variable {p n m j k i a b h : ℕ} {I : Type}
variable {D E F : ℕ → Duo I} {M : Model I}
variable [Fintype I]

lemma Same.keep_eq (v : Same D E n) : keep D n=keep E n := by
  funext x
  exact propext (forall_congr' fun i => forall_congr' fun h => by rw [v i h])

lemma Same.weight (v : Same D E n) (M : Model I) : M.weight D n=M.weight E n := by
  rw [Model.weight,Model.weight,v.keep_eq]

lemma trunc (D : ℕ → Duo I) (v : j≤ n) (x : I → ℚ) (g : keep D n x) : keep D j x :=
  fun i h => g i (h.trans_le v)

lemma Path.take (v : Path M D n) (h : j≤ n) : Path M D j where
  rich := by
    obtain ⟨H,t,b,a⟩ := v.rich
    exact ⟨H,t,b,fun i => trunc D h _ (a i)⟩
  good i t := v.good i (t.trans_le h)
  mark i t := v.mark i (t.trans_le h)
  ask i t := v.ask i (t.trans_le h)

lemma Path.limit (v : Path M D n) :
    0< M.weight D n ∧ M.weight D n ≤ cap I M.box := limits v.rich

lemma Path.inc (v : Path M D n) (h : j≤ n) : M.weight D j≤ M.weight D n :=
  Nat.le_of_dvd v.limit.1 (SigmaIndex.mono _ (trunc D h))

lemma both (D : ℕ → Duo I) (j : ℕ) : Both (D j) (keep D (j+1)) :=
  ⟨fun _ t => (t j (Nat.lt_succ_self _)).1,fun _ t => (t j (Nat.lt_succ_self _)).2⟩

lemma pair (v : Path M D n) (w : Path M E m) (h : Same D E j) (s : j< n) (t : j< m) :
    ∃ r,Ratio M.low (D j) (E j) r := by
  obtain ⟨r,a⟩ := v.ask j s
  obtain ⟨b,k⟩ := w.ask j t
  rw [h.ask M] at a
  exact ⟨_,a.trans k.inv⟩

#print axioms Same.keep_eq
#print axioms Same.weight
#print axioms trunc
#print axioms Path.take
#print axioms Path.limit
#print axioms Path.inc
#print axioms both
#print axioms pair
end
end SigmaTree
