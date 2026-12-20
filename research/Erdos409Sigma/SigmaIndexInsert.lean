import SigmaIndexCramer
import SigmaIndexCancel

/-! Old determinants at any bounded test point clear all new row denominators. -/

namespace SigmaIndex
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaMinor
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}
variable {S T : (I → ℚ) → Prop} {u v : I → ℤ} {d g : ℕ} {r t : ℚ}


lemma insert (w : ok B S H) (h : ∀ j,(v j).natAbs ≤ B) (a : S (vec v)) (i : I) :
    ok B S (H.updateRow i v) := by
  constructor
  · intro k j
    rw [updateRow_apply]
    split
    · exact h j
    exact w.1 _ _
  intro r
  by_cases t : r=i
  · have e : (mat (H.updateRow i v)).row r=vec v := by
      ext j
      change ((H.updateRow i v r j):ℚ)=(v j:ℚ)
      rw [updateRow_apply,ite_eq_left t]
    rwa [e]
  have e : (mat (H.updateRow i v)).row r=(mat H).row r := by
    ext j
    change ((H.updateRow i v r j):ℚ)=(H r j:ℚ)
    rw [updateRow_apply,ite_eq_right t]
  rw [e]
  exact w.2 r

def Integral (x : I → ℚ) (S : (I → ℚ) → Prop) :=
  ∀ z,S z → ∃ m : ℤ,form x z=m

lemma clear (w : ok B S H) (h : Bounded B y) (a : S y)
    (e : ∀ i,∃ m : ℤ,form x ((mat H).row i)=m) :
    ∃ n : ℤ,(H.det:ℚ)*form x y=index B S*n := by
  choose v t q using h
  have l : y=vec v := funext q
  rw [l,identity]
  rw [l] at a
  choose g u using fun i => Int.natCast_dvd.mpr (divides (insert w t a i))
  choose b r using e
  refine ⟨∑ i,g i*b i,?_⟩
  rw [Int.cast_sum,mul_sum]
  exact sum_congr rfl fun i _ => by rw [u,r,Int.cast_mul,Int.cast_mul,Int.cast_natCast,mul_assoc]

#print axioms insert
#print axioms clear
end
end SigmaIndex
