import SigmaOffsetNorm

/-! A single size for all four deviations of a polynomial from the negative identity. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
variable {u v g h : Delta}

def Delta.mass (u : Delta) :=
  max (max (padicNorm 2 u.a) (padicNorm 2 u.b)) (max (padicNorm 2 u.c) (padicNorm 2 u.d))

structure Bounds (M : ℚ) (u : Delta) : Prop where
  a : Box M u.a
  b : Box M u.b
  c : Box M u.c
  d : Box M u.d

lemma bounds (p : u.mass ≤ M) : Bounds M u := by
  simp only [Delta.mass,max_le_iff] at p
  exact ⟨p.1.1,p.1.2,p.2.1,p.2.2⟩

lemma mass_lt (a : Low M u.a) (b : Low M u.b) (c : Low M u.c) (d : Low M u.d) :
    u.mass < M := max_lt (max_lt a b) (max_lt c d)

lemma mass_zero (p : u.mass ≤ 0) : ∀ t : ℚ,u.val t= -t := by
  have z {x : ℚ} (a : Box 0 x) : x=0 :=
    padicNorm.zero_of_padicNorm_eq_zero (le_antisymm a (padicNorm.nonneg _))
  obtain ⟨a,b,c,d⟩ := bounds p
  intro t
  simp [Delta.val,z a,z b,z c,z d]

#print axioms bounds
#print axioms mass_lt
#print axioms mass_zero
end
end SigmaOffset
