import SigmaQuarticMarkSurvive

/-! Extract exactly one copy of the marked prime from the square part away from two exceptional sets. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial
open scoped Classical
variable {u v A T d : ℤ} {F G H B D : ℤ[X]}
local notation "Z₂" => ZMod 2
open Finset
variable {Y N q : ℕ} {K : Type} [Field K]
open SigmaPolyGraph (Mark Separate)
variable {i b r s z k : ℕ} {S : Finset ℕ}

lemma square_divides {x y a : ℕ} (p : r.Prime) (e : a*r^2=x^2*y)
    (w : ¬r^2∣y) : r∣x := by
  by_contra h
  have c := (p.coprime_iff_not_dvd.mpr h).pow_right 2
  exact w ((c.pow_left 2).dvd_of_dvd_mul_left ⟨a,by rw [←e,mul_comm]⟩)

lemma square_cancel {x : ℕ} (p : b.Prime) (e : x^2 ∣ N*b) (n : 0< N) (w : N< b) :
    x^2 ∣ N := by
  have h : ¬b ∣ x := by
    intro t
    have k : b^2 ∣ N*b := dvd_trans (pow_dvd_pow_of_dvd t 2) e
    have a := Nat.le_of_dvd (Nat.mul_pos n p.pos) k
    rw [sq] at a
    exact w.not_ge (Nat.le_of_mul_le_mul_right a p.pos)
  exact ((p.coprime_iff_not_dvd.mpr h).symm.pow_left 2).dvd_of_dvd_mul_right e

lemma extract (p : r.Prime) (e : u*(b:ℤ)*r^2=(d:ℤ)^2*v)
    (z : ¬r^2∣v.natAbs) : ∃ a : ℤ,d=a*r ∧ u*(b:ℤ)=a^2*v := by
  have h := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h
  have c := Int.natCast_dvd.mpr (square_divides p h z)
  obtain ⟨x,w⟩ := c
  refine ⟨x,w.trans (mul_comm ..),?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr p.ne_zero : (r:ℤ)≠0))
  rw [e,w]
  ring

lemma split_fourth (p : r.Prime) (e : u*(b:ℤ)=d^2*v)
    (w : r^2∣b) (z : ¬r^2∣v.natAbs) : r^2 ∣ (d*(r:ℤ)).natAbs := by
  have h := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h
  obtain ⟨k,f⟩ := w
  rw [f,mul_comm (r^2),←mul_assoc] at h
  have q := square_divides p h z
  rw [Int.natAbs_mul,Int.natAbs_natCast,sq]
  exact mul_dvd_mul_right q _

#print axioms square_divides
#print axioms square_cancel
#print axioms extract
#print axioms split_fourth
end
end SigmaQuarticMark
