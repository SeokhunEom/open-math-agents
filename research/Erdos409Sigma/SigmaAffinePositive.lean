import SigmaAffineMatching

/-! Large cofactor samples exclude constant charts. The rational and integral degrees agree. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}
variable {f g : Fin 4 → ℤ}
variable {e h : Change}
open Change
set_option exponentiation.threshold 5000
variable {t w : ℚ}

lemma Model.graph_deg (m : Model R q a x f) : (graph x f).natDegree=(cubic f).natDegree := by
  have i : (x:ℚ) ≠ 0 := by exact_mod_cast m.ne
  rw [graph,natDegree_mul_C (inv_ne_zero i)]
  exact natDegree_map_eq_of_injective (Int.cast_injective (α:=ℚ)) _

lemma Model.positive (m : Model R q a x f) (e : R^2048 ≤ a) :
    0 < (graph x f).natDegree := by
  rw [m.graph_deg]
  by_contra! t
  have h := m.value
  have v : (cubic f).coeff 0=f 0 := cubic_coeff _ 0
  rw [eq_C_of_natDegree_eq_zero (show (cubic f).natDegree=0 by omega),v,eval_C] at h
  have big : R^512 < a := high m.den.big e (by decide)
  have aa : 0 ≤ a := (pow_nonneg m.den.pos.le _).trans e
  have i := (m.coef 0).bound
  rw [h,abs_mul,abs_of_nonneg aa] at i
  have pos := abs_pos.mpr m.ne
  exact big.not_ge ((le_mul_of_one_le_left aa (by omega : 1 ≤ |x|)).trans i)

#print axioms Model.graph_deg
#print axioms Model.positive
end
end SigmaAffineLift
