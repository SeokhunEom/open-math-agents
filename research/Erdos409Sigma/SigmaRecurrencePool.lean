import SigmaRecurrenceRoots

/-! A bounded algebraic degree and a monic relation with coefficients in the signed unit interval leave only finitely many possible complex numbers. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}

theorem finite (d : ℕ) : (Pool d).Finite := by
  let K : ℕ := Nat.ceil (max (2:ℝ) 1 ^ d * d.choose (d / 2))
  have b := bUnion_roots_finite (algebraMap ℤ ℂ) d (Set.finite_Icc (-(K:ℤ)) K)
  refine b.subset fun z h => ?_
  obtain ⟨p,g,t,v,r⟩ := low h
  simp only [Set.mem_iUnion]
  refine ⟨p,⟨t,fun i => ?_⟩,?_⟩
  · rw [Set.mem_Icc,←abs_le,←@Int.cast_le ℝ]
    have a := coeff_bdd_of_roots_le (algebraMap ℤ ℂ) g (IsAlgClosed.splits _) t r i
    rw [coeff_map,eq_intCast,Complex.norm_intCast] at a
    rw [Int.cast_abs,Int.cast_natCast]
    exact a.trans (Nat.le_ceil _)
  · exact (mem_rootSet.mpr ⟨g.ne_zero,v⟩ : z ∈ p.rootSet ℂ)

#print axioms finite
end
end SigmaRecurrence
