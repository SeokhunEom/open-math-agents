import Mathlib

/-! Coprimality at a transcendental parameter from a single cubic specialization. -/

namespace SigmaSeparation
noncomputable section
open scoped Classical
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : L}

lemma padded (f g : L[X]) {m n : ℕ} (a : f.natDegree ≤ m) (b : g.natDegree ≤ n)
    (d0 : m ≠ 0) (c : resultant f g m n ≠ 0) : IsCoprime f g := by
  by_contra h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le b
  apply c
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl,resultant_add_left_deg _ _ _ _ _ le_rfl]
  by_cases d : f = 0 ∧ g = 0
  · obtain ⟨rfl,rfl⟩ := d
    have u : k ≠ 0 := by simpa using d0
    simp [zero_pow u]
  rw [resultant_eq_zero_iff.mpr ⟨not_and_or.mp d,h⟩,mul_zero,mul_zero]

lemma specialise (h : Transcendental K x) (f g : K[X][X])
    (a : f.natDegree ≤ 3)
    (b : f.map (evalRingHom (-1)) = X^3)
    (c : eval 0 (g.map (evalRingHom (-1))) ≠ 0) :
    IsCoprime (f.map (aeval x : K[X] →ₐ[K] L).toRingHom)
      (g.map (aeval x : K[X] →ₐ[K] L).toRingHom) := by
  refine padded _ _ (natDegree_map_le.trans a) natDegree_map_le (by decide) ?_
  rw [resultant_map_map]
  have t : resultant f g 3 g.natDegree ≠ 0 := by
    intro j
    have v := congrArg (evalRingHom (-1)) j
    rw [←resultant_map_map,b,map_zero] at v
    have m := resultant_X_sub_C_pow_left (0 : K) (g.map (evalRingHom (-1))) 3
      g.natDegree natDegree_map_le
    rw [map_zero,sub_zero] at m
    exact pow_ne_zero 3 c (m.symm.trans v)
  exact fun j => h ⟨_,t,j⟩

#print axioms padded
#print axioms specialise
end
end SigmaSeparation
