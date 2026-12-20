import SigmaQuarticMarkPin

/-! A small factor cannot lose degree at two when the leading coefficient is exactly twice an odd number. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial
open scoped Classical
variable {u v A T d : ℤ} {F G H B D : ℤ[X]}
local notation "Z₂" => ZMod 2

lemma lc (p : F.leadingCoeff % 2 ≠ 0) : (red F).natDegree=F.natDegree := by
  apply natDegree_map_eq_iff.mpr
  left
  change (F.leadingCoeff : Z₂)≠0
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact fun d => p (Int.emod_eq_zero_of_dvd d)

lemma small_factor (a : 0< A) (m : A % 4 = 1) (t : Odd T) (f : G ∣ pin A T)
    (d : G.natDegree≤2) : (red G).natDegree=G.natDegree := by
  have ⟨p,q⟩ := pin_top (T:=T) a
  have l := pin_red (show Odd A from Int.odd_iff.mpr (by omega)) t
  have z := pos (G:=pin A T) (by omega)
  obtain ⟨H,k⟩ := f
  rw [k] at z p q l
  rw [leadingCoeff_mul] at q
  have w := mul_ne_zero_iff.mp z
  rw [natDegree_mul w.1 w.2] at p
  by_cases b : G.leadingCoeff % 2 ≠ 0
  · exact lc b
  have c : H.leadingCoeff % 2 ≠ 0 := by
    intro h
    obtain ⟨x,u⟩ := Int.dvd_of_emod_eq_zero (not_not.mp b)
    obtain ⟨y,v⟩ := Int.dvd_of_emod_eq_zero h
    rw [u,v] at q
    have e : 4∣A+1 := ⟨x*y,by rw [←q];ring⟩
    omega
  have b' : red H ∣ X^4 := by rw [←l,map_mul];exact dvd_mul_left _ _
  have i := natDegree_le_of_dvd b' (pow_ne_zero _ X_ne_zero)
  rw [lc c,natDegree_X_pow] at i
  omega

lemma mono_div {P : (ZMod 2)[X]} {j : ℕ} (h : P ∣ X^j) : P=X^P.natDegree := by
  suffices e : ∃ k : ℕ, P = X^k by
    obtain ⟨k,rfl⟩ := e
    rw [natDegree_X_pow]
  induction j generalizing P with
  | zero =>
    obtain ⟨a,b,rfl⟩ := Polynomial.isUnit_iff.mp (isUnit_of_dvd_one (by simpa using h))
    have z := b.ne_zero
    have e : a=1 := by fin_cases a;exact (z rfl).elim; rfl
    exact ⟨0,by rw [e,pow_zero,map_one]⟩
  | succ j ih =>
    obtain ⟨Y,g⟩ := h
    rw [pow_succ'] at g
    have e : X ∣ P*Y := by rw [←g];exact dvd_mul_right _ _
    rcases prime_X.dvd_or_dvd e with ⟨V,rfl⟩|⟨V,rfl⟩
    · rw [mul_assoc] at g
      obtain ⟨k,rfl⟩ := ih (P:=V) ⟨Y,mul_left_cancel₀ X_ne_zero g⟩
      exact ⟨k+1,(pow_succ' ..).symm⟩
    rw [mul_left_comm P] at g
    exact ih ⟨V,mul_left_cancel₀ X_ne_zero g⟩

#print axioms lc
#print axioms small_factor
#print axioms mono_div
end
end SigmaQuarticMark
