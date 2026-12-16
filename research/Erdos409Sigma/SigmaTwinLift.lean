import SigmaTwinAffine

/-! A bounded additive functional vanishing on generators modulo two vanishes on the whole ring. -/

namespace SigmaTwin
noncomputable section
open Finset
open scoped Classical
variable {R S : Type} [CommRing R] [CommRing S]

abbrev Double (R : Type) [CommRing R] := Ideal.span ({(2:R)} : Set R)
abbrev red (R : Type) [CommRing R] := Ideal.Quotient.mk (Double R)

lemma red_two : (2 : R ⧸ Double R) = 0 := by
  rw [←map_ofNat (red R)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

def Spanned (v : R) := ∀ z : R, Line (red R v) (red R z)

lemma Spanned.split {v : R} (h : Spanned v) (z : R) :
    ∃ a b : ℤ,∃ u : R,z=a • (1:R)+b • v+(u+u) := by
  obtain ⟨a,b,e⟩ := h z
  have t : z-((a:R)+b*v) ∈ Double R := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change red R _ = 0
    rw [map_sub,map_add,map_mul,map_intCast,map_intCast,e,sub_self]
  obtain ⟨u,r⟩ := Ideal.mem_span_singleton.mp t
  refine ⟨a,b,u,?_⟩
  rw [zsmul_eq_mul,zsmul_eq_mul,mul_one,←two_mul,←r]
  abel

lemma Spanned.lift {v : R} (h : Spanned v) (f : R →+ ℚ)
    (a : f 1 = 0) (b : f v = 0) {B : ℚ} (p : 0 < B)
    (d : ∀ z, padicNorm 2 (f z) ≤ B) (z : R) : f z = 0 := by
  have e : ∀ n : ℕ,∀ x : R,padicNorm 2 (f x) ≤ (1/2)^n*B := by
    intro n
    induction n with
    | zero => simpa using d
    | succ n ih =>
      intro x
      obtain ⟨r,s,u,k⟩ := h.split x
      rw [k,map_add,map_add,map_zsmul,map_zsmul,a,b,smul_zero,smul_zero,add_zero,zero_add,
        map_add,←two_mul,padicNorm.mul]
      have t : padicNorm 2 2 = 1/2 := by
        simpa using padicNorm.padicNorm_p (by decide : 1 < 2)
      rw [t,pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih u) (by norm_num)
  apply padicNorm.zero_of_padicNorm_eq_zero (p:=2)
  by_contra ne
  have pos := lt_of_le_of_ne (padicNorm.nonneg (p:=2) (f z)) (Ne.symm ne)
  obtain ⟨n,ub⟩ := exists_pow_lt_of_lt_one (div_pos pos p) (by norm_num : (1/2:ℚ)<1)
  exact (e n z).not_gt ((lt_div_iff₀ p).mp ub)

#print axioms red_two
#print axioms Spanned.split
#print axioms Spanned.lift
end
end SigmaTwin
