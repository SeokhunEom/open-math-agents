import SigmaTideContent

/-! A small coefficient denominator cannot survive in a factor of a polynomial taking a rough value. -/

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

lemma denominator {a : ℚ} {b : ℤ} (e : (y:ℚ)*a=b) : a.den∣y := by
  have k : (y:ℤ)*a.num=b*a.den := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [←Rat.mul_den_eq_num,←mul_assoc,e]
  have v : (a.den:ℤ)∣(y:ℤ)*a.num := ⟨b,k.trans (mul_comm ..)⟩
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at v
  exact a.reduced.symm.dvd_of_dvd_mul_right v

lemma whole_of_den (m : ∀ j,(f.coeff j).den=1) : Whole f := by
  obtain ⟨n,p,F,e⟩ := SigmaAtlas.denominator f
  apply cancel p e
  refine (C_dvd_iff_dvd_coeff ..).mpr ?_
  intro j
  refine ⟨(f.coeff j).num,?_⟩
  have t := congrArg (fun P : ℚ[X] => P.coeff j) e
  simp only [coeff_map,Int.coe_castRingHom,coeff_C_mul] at t
  apply Int.cast_injective (α:=ℚ)
  rw [Int.cast_mul,Int.cast_natCast,(Rat.den_eq_one_iff _).mp (m j)]
  exact t

theorem whole (s : Whole (f*g)) (v : eval (x:ℚ) g=y) (p : Rough L y)
    (h : ∀ j,(f.coeff j).den≤ L) : Whole f := by
  obtain ⟨A,e⟩ := clear_other s v
  apply whole_of_den
  intro j
  have t := congrArg (fun P : ℚ[X] => P.coeff j) e.symm
  simp only [coeff_map,Int.coe_castRingHom,coeff_C_mul] at t
  have r := denominator t
  have u := (f.coeff j).den_pos
  exact le_antisymm (le_of_not_gt (fun z => (p _ z r).not_ge (h j))) u

#print axioms denominator
#print axioms whole_of_den
#print axioms whole
end
end SigmaTide
