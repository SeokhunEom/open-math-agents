import SigmaKeelRational

/-! Positive degree turns the relative leading change into a power of the affine slope. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

variable {f : ℚ[X]}

lemma up_d (P : ℤ[X]) : (up P).natDegree=P.natDegree :=
  natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective _

lemma up_l (P : ℤ[X]) : (up P).leadingCoeff=(P.leadingCoeff:ℚ) :=
  leadingCoeff_map_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective _

lemma Gain.slope (g : Gain L k P Q U) (d : 0< P.natDegree) (b : P.natDegree≤5)
    (f₀ : f.natDegree≤1) (e : up Q=(up P).comp f) (w : k*((f.coeff 1).den^5+1)< L) :
    U ∧ (f.coeff 1)^P.natDegree=1 := by
  have c := congrArg natDegree e
  rw [natDegree_comp,up_d,up_d,g.degree] at c
  have o : f.natDegree=1 := by
    by_contra! t
    rw [show f.natDegree=0 by omega,mul_zero] at c
    omega
  obtain ⟨r,v,h,y⟩ := g.ratio
  have l := congrArg leadingCoeff e
  rw [leadingCoeff_comp (by omega),up_d,up_l,up_l,show f.leadingCoeff=f.coeff 1 by
    rw [leadingCoeff,o],h] at l
  have u₀ : (P.leadingCoeff:ℚ)≠0 := Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr g.start)
  have a := mul_left_cancel₀ u₀ l
  subst r
  have m := v.fifth b w
  exact ⟨y m,m⟩

#print axioms up_d
#print axioms up_l
#print axioms Gain.slope
end
end SigmaKeel
