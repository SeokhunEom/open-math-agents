import SigmaQuarticMarkMonomials

/-! The second output is squarefree up to content, via the derivative of X^6-X modulo two. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial
open scoped Classical
variable {u v A T d : ℤ} {F G H B D : ℤ[X]}
local notation "Z₂" => ZMod 2

def twice (u d : ℤ) (B D : ℤ[X]) :=
  (C d ^2 * B+C u)*(D^2+C d*D+C d^2)-C u*C d^2

lemma second_deg (o : 2*D.natDegree+B.natDegree=5) :
    (twice u d B D).natDegree ≤ 5 := by
  have a : (C d ^2 * B+C u).natDegree ≤ B.natDegree := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      simp
    simp
  have b : (D^2+C d*D+C d^2).natDegree ≤ 2*D.natDegree := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · rw [natDegree_pow]
      apply natDegree_mul_le.trans
      rw [natDegree_C]
      omega
    simp
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (by omega)
  exact natDegree_mul_le.trans (by simp)

lemma second_mod (l : Line A T u v) (e : row A T u v=D^2*B) (p : 0< D.natDegree)
    (o : Odd d) : red (twice u d B D) = X^5+X^4+X^3+X^2+X := by
  obtain ⟨a,_,g,x,y⟩ := decomposition l e p
  simp only [twice,map_add,map_mul,map_sub,map_pow,red_C,
    ZMod.intCast_eq_one_iff_odd.mpr o,ZMod.intCast_eq_one_iff_odd.mpr a,map_one,x,y]
  rcases (show D.natDegree=1 ∨ D.natDegree=2 by omega) with h|h
  · rw [h,show B.natDegree=3 by omega]
    ring
  rw [h,show B.natDegree=1 by omega]
  ring

lemma simple (h : F.natDegree≤5) (m : red F=X^5+X^4+X^3+X^2+X) :
    SigmaPolyGraph.Separate F (derivative F) := by
  have n : (red F).natDegree=5 := by rw [m];compute_degree!
  have r : derivative ((X-1)*red F)=1 := by
    rw [m,show (X-1)*(X^5+X^4+X^3+X^2+X : (ZMod 2)[X])=X^6-X by ring]
    rw [map_sub,derivative_X_pow,derivative_X]
    rw [map_natCast]
    norm_num
    linear_combination (3*X^5-1)*zerotwo
  intro H _ y z
  have d : red H ∣ 1 := by
    rw [←r,derivative_mul,←red_deriv]
    exact dvd_add (dvd_mul_of_dvd_right (map_dvd red y) _)
      (dvd_mul_of_dvd_right (map_dvd red z) _)
  exact (full (by decide) h n y).symm.trans (natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one d))

theorem separated (l : Line A T u v) (e : row A T u v=D^2*B) (p : 0< D.natDegree)
    (o : Odd d) : SigmaPolyGraph.Separate (twice u d B D) (derivative (twice u d B D)) :=
  simple (second_deg (decomposition l e p).2.2.1) (second_mod l e p o)

#print axioms second_deg
#print axioms second_mod
#print axioms simple
#print axioms separated
end
end SigmaQuarticMark
