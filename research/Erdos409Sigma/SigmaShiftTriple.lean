import SigmaShiftNormal

/-! There are at most two projective classes for the third coordinates in a collection of diagonally affine images of one generic transition. -/

namespace SigmaShift
noncomputable section
open Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {q a r b : L}
local notation "ι" => algebraMap K L

open IntermediateField

def Similar (K : Type*) [Field K] [Algebra K L] (q a r b q' a' r' b' : L) :=
  Equivalent K q q' ∧ Equivalent K a a' ∧ Equivalent K r r' ∧ Equivalent K b b'

def Proportional (K : Type*) [Field K] [Algebra K L] (x y : L) :=
  ∃ c : K, c ≠ 0 ∧ y=algebraMap K L c*x

theorem triple [CharZero L] {q' a' r' b' q'' a'' r'' b'' : L}
    (v : Free K q a) (w : Free K r b)
    (e : base q a r b) (f : base q' a' r' b') (g : base q'' a'' r'' b'')
    (l : Similar K q a r b q' a' r' b') (t : Similar K q a r b q'' a'' r'' b'') :
    Proportional K r r' ∨ Proportional K r r'' ∨ Proportional K r' r'' := by
  obtain ⟨m,y,d,h,j⟩ := normalize f l.1 l.2.1 l.2.2.1 l.2.2.2
  obtain ⟨n,z,c,k,i⟩ := normalize g t.1 t.2.1 t.2.2.1 t.2.2.2
  by_cases hs : m.s=0
  · exact Or.inl ⟨d,h,by simpa [hs] using j⟩
  by_cases ht : n.s=0
  · exact Or.inr (Or.inl ⟨c,k,by simpa [ht] using i⟩)
  have a := unique (F:=adjoin K {q}) (E:=adjoin K {r})
    (mem_adjoin_simple_self _ _) (mem_adjoin_simple_self _ _)
    v.next w.out v.first w.first v.nonzero e y z hs ht
  refine Or.inr (Or.inr ⟨c/d,div_ne_zero k h,?_⟩)
  have p : ι d≠0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr h
  rw [i,j,a,map_div₀,←mul_assoc,div_mul_cancel₀ _ p]

#print axioms triple
end
end SigmaShift
