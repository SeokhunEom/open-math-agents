import SigmaSeparationSpecial

/-! The quartic state map and its residual cubic. -/

namespace SigmaSeparation
noncomputable section
open scoped Classical
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : L}

def state {R : Type} [CommRing R] (s : R) : R[X] :=
  X^3*(X+1)+C s*(X^2+X+1)

lemma state_ne (s : K) : state s ≠ 0 := by
  have e : (state s).natDegree = 4 := by
    unfold state
    compute_degree!
  intro k
  simp [k] at e

lemma fibre (s : L) (g : x^3*(x+1)+s*(x^2+x+1)=0) :
    factor x*(X-C x)=C (x^2+x+1)*state s := by
  have j := congrArg (C : L →+* L[X]) g
  simp only [map_add,map_mul,map_pow,map_one,map_zero] at j
  simp only [state,factor,map_add,map_mul,map_pow,map_one]
  linear_combination -(X^2+X+1)*j

lemma state_eval {s : K} :
    aeval x (state s) = x^3*(x+1)+algebraMap K L s*(x^2+x+1) := by
  simp [state]

lemma state_map {s : K} :
    (state s).map (algebraMap K L) = state (algebraMap K L s) := by
  simp [state]

#print axioms state_ne
#print axioms fibre
#print axioms state_eval
#print axioms state_map
end
end SigmaSeparation
