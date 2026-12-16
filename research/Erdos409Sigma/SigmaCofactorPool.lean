import SigmaCofactorSparse

/-! A sparse common set meets one of the first two rows of every rigid path with small cofactors. -/

namespace SigmaCofactor
noncomputable section
open scoped Classical
open Filter Finset Polynomial
open SigmaTurning (Frame Run Record Scale total Cubic)
open SigmaRigidPaths (Matches Rigid Seen charts Nonlinear OnAny Three)
open SigmaAtlas (Bidegree Residues)
open SigmaSieve (Chain)
variable {N B i j k n : ℕ} {Z : ℕ → Frame} {q a : ℕ → ℕ}
variable {P : ℚ[X]} {L : Finset (ℕ → Frame)} {D : Finset (Polynomial (ℤ[X]))}

def pool (B : ℕ) (L : Finset (ℕ → Frame)) :=
  L.biUnion fun Z => ((pairs B (charts Z 0).2) ∪ (pairs B (charts Z 1).2)).image Prod.swap

lemma pool_bound (h : Scale B N) (a : L.card^96≤N) (s : 4^96≤N) :
    (pool B L).card^96≤N^94 := by
  have f : (pool B L).card ≤ L.card*(4*B^23) := by
    apply card_biUnion_le_card_mul
    intro Z _
    refine card_image_le.trans ((card_union_le _ _).trans ?_)
    rw [show 4*B^23=2*B^23+2*B^23 by ring]
    exact Nat.add_le_add (sparse h _) (sparse h _)
  apply (Nat.pow_le_pow_left f _).trans
  rw [mul_pow,mul_pow,←pow_mul,show 23*96=24*92 by decide,pow_mul B 24 92]
  apply (Nat.mul_le_mul a (Nat.mul_le_mul s (Nat.pow_le_pow_left h.lower _))).trans
  rw [←pow_succ',←pow_succ']

lemma pool_mem (h : Scale B N) (m : Seen N 3 L q a)
    (x : ∀ j≤1,a j^3≤N^5) : ∃ j≤1,(q j,a j)∈pool B L := by
  obtain ⟨Z,l,p⟩ := m
  obtain ⟨j,v,d⟩ := direct p
  have e : (a j,q j)∈pairs B (charts Z j).2 := by
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (size h (x j v))),
      mem_range.mpr (Nat.lt_succ_of_le (h.long (p.1.run.row j (by omega))).1)⟩,
      d.2,evaluate p v d⟩
  refine ⟨j,v,mem_biUnion.mpr ⟨Z,l,mem_image.mpr ⟨(a j,q j),?_,rfl⟩⟩⟩
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · exact mem_union_left _ e
  exact mem_union_right _ e

#print axioms pool_bound
#print axioms pool_mem
end
end SigmaCofactor
