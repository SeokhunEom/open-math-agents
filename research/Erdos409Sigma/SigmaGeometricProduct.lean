import SigmaGeometricTaylor

/-! Leibniz gives multiplicativity by induction on the coefficient. -/

namespace SigmaGeometric
noncomputable section
open scoped Classical PowerSeries
open PowerSeries
variable {F R E : Type} [Field F] [CommRing R] [Algebra F R] [Field E] [CharZero E]
variable (D : Derivation F R R) (f : R →+* E)

lemma prodCoeff (n : ℕ) (x y : R) :
    coeff n (taylor D f (x*y)) = coeff n (taylor D f x*taylor D f y) := by
  induction n generalizing x y with
  | zero => rw [coeff_mul]; simp [start]
  | succ n h =>
    have w : (n:E)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
    apply mul_right_cancel₀ w
    rw [←coeff_derivative,←coeff_derivative,shiftedTaylor,D.leibniz,
      smul_eq_mul,smul_eq_mul,sumTaylor,map_add,h,h,Derivation.leibniz,
      smul_eq_mul,smul_eq_mul,shiftedTaylor,shiftedTaylor,map_add]

def lift : R →+* E⟦X⟧ where
  toFun := taylor D f
  map_one' := by rw [atConstant D f D.map_one_eq_zero,map_one,map_one]
  map_zero' := by rw [atConstant D f D.map_zero,map_zero,map_zero]
  map_add' := sumTaylor D f
  map_mul' := fun x y => PowerSeries.ext fun n => prodCoeff D f n x y

lemma vanishes {x : R} (e : D x=0) (h : f x=0) : lift D f x=0 := by
  change taylor D f x=0
  rw [atConstant D f e,h,map_zero]

lemma detected {x : R} (h : derivative (lift D f x)=0) : f (D x)=0 := by
  change derivative (taylor D f x)=0 at h
  rw [shiftedTaylor] at h
  rw [←start D f (D x),h,map_zero]

#print axioms prodCoeff
#print axioms vanishes
#print axioms detected
end
end SigmaGeometric
