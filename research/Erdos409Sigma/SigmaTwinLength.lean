import SigmaTwinVisits

/-! A finite list of affine slopes bounds the length of a quartic trajectory quadratically. -/

namespace SigmaTwin
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaTurning (Before nextVal state)
open SigmaDyadic (Edge Transfer)
variable {P Q T : ℚ[X]} {m n v w x : ℚ} {q r a b s t : ℤ}
variable {K i j : ℕ} {F : ℕ → ℚ[X]} {X₀ Y₀ : ℕ → ℤ} {G : ℕ → ℚ}
open SigmaDyadic (Chain)

theorem pairs (h : Chain K F X₀ Y₀ G) (p : ∀ i<K,3 ≤ Y₀ i)
    (S : Finset (ℚ × ℚ)) (c : ∀ i,0 < i → i+3 < K → (G i,G (i+1)) ∈ S) :
    K ≤ 2*S.card+4 := by
  let V := Ico 1 (K-3)
  let U (r : ℚ × ℚ) := V.filter fun i => (G i,G (i+1))=r
  have t (r : ℚ × ℚ) (i) (e : i ∈ U r) : 0 < i ∧ i+3 < K := by
    obtain ⟨a,b⟩ := mem_Ico.mp (mem_filter.mp e).1
    omega
  have k : V ⊆ S.biUnion U := by
    intro i e
    obtain ⟨a,b⟩ := mem_Ico.mp e
    exact mem_biUnion.mpr ⟨_,c i a (by omega),mem_filter.mpr ⟨e,rfl⟩⟩
  have g : V.card ≤ 2*S.card := by
    apply (card_le_card k).trans
    apply card_biUnion_le.trans
    have l (r : ℚ × ℚ) (_ : r ∈ S) : (U r).card ≤ 2 :=
      visits (m:=r.1) (n:=r.2) h p (t r) (fun _ e => (mem_filter.mp e).2)
    simpa [mul_comm] using sum_le_sum l
  rw [show V = Ico 1 (K-3) from rfl,Nat.card_Ico] at g
  omega

theorem length (h : Chain K F X₀ Y₀ G) (p : ∀ i<K,3 ≤ Y₀ i)
    (S : Finset ℚ) (c : ∀ i,0 < i → i+2 < K → G i ∈ S) :
    K ≤ 2*S.card^2+4 := by
  have b := pairs h p (S ×ˢ S) (fun i a z =>
    mem_product.mpr ⟨c _ a (by omega),c _ (Nat.succ_pos i) z⟩)
  rwa [card_product,←sq] at b

theorem single (h : Chain K F X₀ Y₀ G) (p : ∀ i<K,3 ≤ Y₀ i)
    (c : ∀ i,0 < i → i+2 < K → G i=m) : K ≤ 6 := by
  simpa using length h p {m} (fun i a b => mem_singleton.mpr (c i a b))

#print axioms pairs
#print axioms length
#print axioms single
end
end SigmaTwin
