import SigmaSurfaceDegreeLayers

/-! Eliminate one leading term without dividing the coefficient ring. -/

namespace SigmaPrimitive
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {R K L : Type} [CommRing R] [IsDomain R] [Field L] [Field K]
variable {φ : R[X] →+* L} {f g : R[X]}

def pivot (f g : R[X]) :=
  C f.leadingCoeff * g - C g.leadingCoeff * f * X^(g.natDegree-f.natDegree)

lemma drop (h : f≠0) (k : g≠0) (u : f.natDegree≤g.natDegree) (p : pivot f g≠0) :
    (pivot f g).natDegree < g.natDegree := by
  have a := leadingCoeff_ne_zero.mpr h
  have b := leadingCoeff_ne_zero.mpr k
  have m := mul_ne_zero (C_ne_zero.mpr a) k
  have n := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr b) h)
    (pow_ne_zero (g.natDegree-f.natDegree) (X_ne_zero (R:=R)))
  have e : degree (C f.leadingCoeff * g)=
      degree (C g.leadingCoeff * f * X^(g.natDegree-f.natDegree)) := by
    rw [degree_eq_natDegree m,degree_eq_natDegree n,natDegree_mul_X_pow,
      natDegree_C_mul a,natDegree_C_mul b,Nat.add_sub_of_le u]
    exact mul_ne_zero (C_ne_zero.mpr b) h
  have t := degree_sub_lt_left e m (by
    rw [leadingCoeff_mul_X_pow,leadingCoeff_mul,leadingCoeff_mul,
      leadingCoeff_C,leadingCoeff_C,mul_comm])
  change degree (pivot f g) < degree (C f.leadingCoeff*g) at t
  rwa [degree_eq_natDegree p,degree_eq_natDegree m,natDegree_C_mul a,
    Nat.cast_lt] at t

omit [IsDomain R] in
lemma evaluate_pivot (a : φ f=0) (b : φ g=0) : φ (pivot f g)=0 := by
  simp [pivot,a,b]

#print axioms drop
#print axioms evaluate_pivot
end
end SigmaPrimitive
