import SigmaTideRead
import SigmaAtlasAll
import SigmaHeavySplit

/-! For two rational factors with integral product, the integral value of either clears the coefficients of the other. -/

namespace SigmaTide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {P Q R A B F G : ℤ[X]} {z w : ℂ} {r s : ℝ} {t u : ℤ} {k j n m : ℕ}
variable {S T : ℤ[X]}
open SigmaIntegralPaths (Whole content_value cancel Models)
open SigmaLattice (Represents)
open SigmaHeavy (Rough)
variable {f g h : ℚ[X]} {d x y L : ℕ}

lemma product_coeff (e : Represents F n f) (a : Represents G m g)
    (s : Whole (f*g)) : (n:ℤ)*m∣F.content*G.content := by
  obtain ⟨J,h⟩ := s
  rw [←content_mul,dvd_content_iff_C_dvd]
  refine ⟨J,?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  unfold Represents at e a
  rw [Polynomial.map_mul,e,a,Polynomial.map_mul,h,map_C]
  simp only [Int.coe_castRingHom,Int.cast_natCast,map_mul]
  ring

theorem clear_other (s : Whole (f*g)) (v : eval (x:ℚ) g=y) : Whole (C (y:ℚ)*f) := by
  obtain ⟨n,p,F,e⟩ := SigmaAtlas.denominator f
  obtain ⟨m,q,G,a⟩ := SigmaAtlas.denominator g
  have r := product_coeff e a s
  have w := content_value G x
  rw [(show Represents G m g from a).eval (x:=(y:ℤ)) (by simpa using v)] at w
  have k : (n:ℤ)∣(C (y:ℤ)*F).content := by
    rw [content_mul,content_C,Int.normalize_coe_nat]
    apply (mul_dvd_mul_iff_right (show (m:ℤ)≠0 by omega)).mp
    apply r.trans
    rw [show (y:ℤ)*F.content*m=F.content*(m*y) by ring]
    exact mul_dvd_mul_left _ w
  apply cancel p _ (dvd_content_iff_C_dvd.mp k)
  unfold Represents
  rw [Polynomial.map_mul,e,map_C]
  simp only [Int.coe_castRingHom,Int.cast_natCast]
  ring

#print axioms product_coeff
#print axioms clear_other
end
end SigmaTide
