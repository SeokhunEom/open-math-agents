import SigmaHashScale

/-! Choose one outcome keeping many points without overrepresenting any small union of color classes. -/

namespace SigmaHash
noncomputable section
open Finset
open scoped Classical
variable {Ω I R T H : Type} [Fintype Ω] {p : ℕ}

def Light (r : I → R) (J : Finset I) (K M : ℕ) : Prop :=
  ∀ i ∈ J, K*(J.filter fun j => r i = r j).card ≤ M

lemma choose [Nonempty Ω] [Fintype T] {Y : Ω → I → Prop} {r : I → R}
    (h : Trial p Y r) (hp : 0 < p) {M k : ℕ} (hk : 0 < k)
    (J : Finset I) (a : J.card ≤ M) (m : M ≤ 2*J.card)
    (b : Light r J (cost T k*p) M) (V : I → T) :
    ∃ w, M ≤ 4*p*(J.filter (Y w)).card ∧
      ∀ A : Set T, 8*k*(J.filter fun i => V i ∈ A).card ≤ M →
        k*((J.filter (Y w)).filter fun i => V i ∈ A).card ≤ (J.filter (Y w)).card := by
  let S := fun A : Set T => J.filter fun i => V i ∈ A
  let B := M/(cost T k*p)
  have v (A : Set T) : S A ⊆ J := filter_subset _ _
  have e (A : Set T) (i : I) (u : i ∈ S A) :
      ((S A).filter fun j => r i = r j).card ≤ B := by
    rw [show B = _ from rfl,Nat.le_div_iff_mul_le (Nat.mul_pos (cost_pos T hk) hp),mul_comm]
    refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (b i (v A u))
    intro j t
    exact mem_filter.mpr ⟨v A (mem_filter.mp t).1,(mem_filter.mp t).2⟩
  have c : (8*k)^2 * Fintype.card (Set T) * p * B ≤ M := Nat.mul_div_le _ _
  obtain ⟨w,l⟩ := simultaneous h M B (8*k) S (fun A => (card_le_card (v A)).trans a) e c
  have f := l Set.univ
  rw [show S Set.univ = J by simp [S]] at f
  simp only [err,Nat.cast_mul,Nat.cast_ofNat] at f
  have y := lower f hk m
  refine ⟨w,y,fun A t => ?_⟩
  have g := l A
  simp only [err,Nat.cast_mul,Nat.cast_ofNat] at g
  have z := upper g hp t y
  simpa only [S,Finset.filter_filter,and_comm] using z

#print axioms choose
end
end SigmaHash
