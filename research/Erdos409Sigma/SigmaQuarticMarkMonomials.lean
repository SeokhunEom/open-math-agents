import SigmaQuarticMarkParity

/-! The two factors of any nontrivial square decomposition reduce to monomials. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial
open scoped Classical
variable {u v A T d : ℤ} {F G H B D : ℤ[X]}
local notation "Z₂" => ZMod 2

lemma red_row (l : Line A T u v) (a : Odd u) (b : Odd v) : red (row A T u v)=X^5 := by
  have w : Odd A := Int.odd_iff.mpr (by have := l.other;omega)
  simp only [row,geo,map_add,map_mul,map_sub,map_pow,map_one,red_C,red_X,
    ZMod.intCast_eq_one_iff_odd.mpr w,ZMod.intCast_eq_one_iff_odd.mpr l.odd,
    ZMod.intCast_eq_one_iff_odd.mpr a,ZMod.intCast_eq_one_iff_odd.mpr b]
  linear_combination (X^4+X^3+X^2+X)*zerotwo

lemma full {n : ℕ} (e : n≠0) (a : F.natDegree≤ n) (b : (red F).natDegree=n)
    (h : G ∣ F) : (red G).natDegree=G.natDegree := by
  obtain ⟨P,rfl⟩ := h
  have g : (red G).natDegree≤ G.natDegree := natDegree_map_le
  rw [map_mul] at b
  have w : red G * red P ≠ 0 := by intro z;rw [z,natDegree_zero] at b;omega
  have j := mul_ne_zero_iff.mp w
  rw [natDegree_mul j.1 j.2] at b
  have m : G*P≠0 := fun p => w (by rw [←map_mul,p,map_zero])
  rw [natDegree_mul (mul_ne_zero_iff.mp m).1 (mul_ne_zero_iff.mp m).2] at a
  have h : (red P).natDegree≤ P.natDegree := natDegree_map_le
  omega

lemma decomposition (l : Line A T u v) (e : row A T u v=D^2*B) (p : 0< D.natDegree) :
    Odd u ∧ Odd v ∧ 2*D.natDegree+B.natDegree=5 ∧ red D=X^D.natDegree ∧
       red B=X^B.natDegree := by
  obtain ⟨G,i,f,j⟩ := SigmaPolyGraph.nonconstant D p
  obtain ⟨a,b⟩ := parity l i j (dvd_trans (pow_dvd_pow_of_dvd f 2) ⟨B,e⟩)
  have s := red_row l a b
  have w : (red (row A T u v)).natDegree=5 := by rw [s,natDegree_X_pow]
  have m := row_deg A T u v
  have y : 5 ≤ (row A T u v).natDegree := w ▸ (natDegree_map_le : (red (row A T u v)).natDegree≤_)
  have t (H : ℤ[X]) (h : H ∣ row A T u v) : red H=X^H.natDegree := by
    rw [←full (by decide) m w h]
    exact mono_div (s ▸ map_dvd red h : red H ∣ X^5)
  refine ⟨a,b,?_,t D (by rw [e];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2≠0)) _),t B ⟨D^2,e.trans (mul_comm ..)⟩⟩
  have z : (row A T u v).natDegree=5 := by omega
  have n := row_ne l
  rw [e] at n z
  rw [natDegree_mul (mul_ne_zero_iff.mp n).1 (mul_ne_zero_iff.mp n).2,natDegree_pow] at z
  exact z

#print axioms red_row
#print axioms full
#print axioms decomposition
end
end SigmaQuarticMark
