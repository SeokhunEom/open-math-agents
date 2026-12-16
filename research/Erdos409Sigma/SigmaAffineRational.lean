import SigmaAffineIdentity

/-! The rational polynomial represented by a chart and the affine argument of the next chart. -/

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

def graph (x : ℤ) (f : Fin 4 → ℤ) := (cubic f).map (Int.castRingHom ℚ)*C (x:ℚ)⁻¹

def atRat (t : ℚ) : ℤ[X] →+* ℚ :=
  (evalRingHom t).comp (mapRingHom (Int.castRingHom ℚ))

@[simp] lemma atRat_C (z : ℤ) : atRat t (C z)=(z:ℚ) := by simp [atRat]
@[simp] lemma atRat_X : atRat t X=t := by simp [atRat]

lemma graph_clear (hx : x ≠ 0) (f : Fin 4 → ℤ) (t : ℚ) :
    atRat t (cubic f) = (graph x f).eval t*x := by
  simp only [graph,eval_mul,eval_C]
  have h : (x:ℚ) ≠ 0 := by exact_mod_cast hx
  rw [mul_assoc,inv_mul_cancel₀ h,mul_one]
  rfl

lemma Model.point (m : Model R q a x f) : (graph x f).eval (q:ℚ)=(a:ℚ) := by
  have h := graph_clear m.ne f q
  have i : (x:ℚ) ≠ 0 := by exact_mod_cast m.ne
  apply mul_right_cancel₀ i
  rw [←h]
  change ((cubic f).map (Int.castRingHom ℚ)).eval ((Int.castRingHom ℚ) q) = _
  rw [eval_map_apply,m.value]
  simp [mul_comm]

lemma Change.Link.ne (p : Link e R q r) : e.slope ≠ 0 :=
  div_ne_zero (by exact_mod_cast p.u0) (by exact_mod_cast p.d0)

lemma Change.Link.arg (p : Link e R q r) (t : ℚ) :
    atRat t e.base = e.d*(e.slope*(t-q)+r) := by
  have h : (e.d:ℚ) ≠ 0 := by exact_mod_cast p.d0
  have a : (e.d:ℚ)*r=e.u*q+e.v := by exact_mod_cast p.eq
  simp only [base,map_add,map_mul,atRat_C,atRat_X,Change.slope]
  rw [mul_add,←mul_assoc,mul_div_cancel₀ _ h,a]
  ring

#print axioms graph_clear
#print axioms Model.point
#print axioms Link.ne
#print axioms Link.arg
end
end SigmaAffineLift
