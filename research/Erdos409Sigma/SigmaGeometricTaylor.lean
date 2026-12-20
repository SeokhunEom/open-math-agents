import SigmaGeometricArithmetic

/-! A residue map gives a Taylor series intertwining a derivation with the formal derivative. -/

namespace SigmaGeometric
noncomputable section
open scoped Classical PowerSeries
open PowerSeries
variable {F R E : Type} [Field F] [CommRing R] [Algebra F R] [Field E] [CharZero E]
variable (D : Derivation F R R) (f : R →+* E)

def taylor (x : R) : E⟦X⟧ :=
  PowerSeries.mk (fun n => f (D^[n] x) / (n.factorial:E))

omit [CharZero E] in
lemma start (x : R) : coeff 0 (taylor D f x)=f x := by
  simp [taylor]

lemma shiftedTaylor (x : R) : derivative (taylor D f x)=taylor D f (D x) := by
  ext n
  rw [coeff_derivative,taylor,taylor,coeff_mk,coeff_mk,Function.iterate_succ_apply,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have h : (n:E)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

omit [CharZero E] in
lemma atConstant {x : R} (z : D x=0) : taylor D f x=C (f x) := by
  ext n
  cases n with
  | zero => simp [start]
  | succ n =>
    have u : ∀ k : ℕ,D^[k] 0=0 := fun k => Function.iterate_fixed D.map_zero k
    simp [taylor,Function.iterate_succ_apply,z,u]

omit [CharZero E] in
lemma sumTaylor (x y : R) : taylor D f (x+y)=taylor D f x+taylor D f y := by
  ext n
  have e : D^[n] (x+y)=D^[n] x+D^[n] y := by
    induction n with
    | zero => rfl
    | succ n h => simp only [Function.iterate_succ_apply',h,map_add]
  simp only [taylor,coeff_mk,map_add,e,add_div]

#print axioms start
#print axioms shiftedTaylor
#print axioms atConstant
#print axioms sumTaylor
end
end SigmaGeometric
