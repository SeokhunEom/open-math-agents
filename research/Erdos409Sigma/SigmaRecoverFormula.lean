import Mathlib

/-! Recover the residue parameter from the value and logarithmic slope of a quartic equation. -/

namespace SigmaRecover
noncomputable section
open scoped Classical
variable {K : Type} [CommRing K] {h w r u v : K}

def phi (r : K) := r^2+r+1

def eqn (h r : K) := h*phi r + r^3*(r+1)

def slope (h w r : K) := (h+1)*phi r + (h*(2*r+1)+4*r^3+3*r^2)*r*w

def lhs (h t v : K) := v^2-2*t*v+2*h*v*t+t^2

def rhs (h t v : K) := 2*v^2-3*t*v+h*v*t+t^2

def obstruction (h x y : K) := h*(x^2-x*y+y^2)*y^2+x^3*(x-y)

def check (h w : K) :=
  let t := h+1-2*h*w
  let v := h*w
  obstruction h (lhs h t v) (rhs h t v)

lemma recover (A : eqn h r=0) (B : slope h w r=0) :
    let t := h+1-2*h*w
    let v := h*w
    phi r*(lhs h t v+r*rhs h t v)=0 := by
  intro t v
  have e : t*(r+1)*phi r-v*(2*r+1)=0 := by
    unfold slope at B
    unfold eqn at A
    dsimp only [t,v]
    unfold phi at *
    linear_combination (r+1)*B-(4*r+3)*w*A
  unfold eqn at A
  unfold lhs rhs
  unfold phi at *
  linear_combination (t-v*(r^2+r+1))*e+(r+2)*v*t*A

lemma eliminate {x y : K} (A : eqn h r=0) (B : x+r*y=0) :
    obstruction h x y=0 := by
  rw [eq_neg_of_add_eq_zero_left B]
  unfold obstruction
  unfold eqn phi at A
  linear_combination y^4*A

theorem check_zero (A : eqn h r=0) (B : slope h w r=0) (p : IsUnit (phi r)) :
    check h w=0 :=
  eliminate A (p.mul_right_eq_zero.mp (recover A B))

#print axioms recover
#print axioms eliminate
#print axioms check_zero
end
end SigmaRecover
