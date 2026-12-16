import SigmaAffineExact

/-! Each individual solution lifts to a small rational polynomial. The scalar in the coefficient relation must be nonzero. -/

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

structure Model (R q a x : ℤ) (f : Fin 4 → ℤ) : Prop where
  den : Size R 512 x
  ne : x ≠ 0
  coef : ∀ i, Size R 512 (f i)
  value : (cubic f).eval q = x*a

lemma cubic_zero (h : R^2048 ≤ q) (t : ∀ i,Size R 512 (f i))
    (e : (cubic f).eval q = 0) : cubic f=0 := by
  have b := (t 0).big
  apply size_root ((cubic_deg f).trans_lt (by decide : 3 < 8)) e
    (high b h (by decide : 516+1 < 2048)).le (by decide)
  exact fun i => cubic_eval_small t (.eight b i)

theorem witness (p : Link e R q r) (l : Link h R r s)
    (i : Row q a r b) (j : Row r b s c)
    (z : R^2048 ≤ q) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (a₀ : 0 ≤ a) (a₃ : a ≤ q^3) (cp : IsCoprime ((r*s)^2) (tri q*tri r)) :
    ∃ x : ℤ,∃ f : Fin 4 → ℤ,Model R q a x f := by
  obtain ⟨x,f,g,t⟩ := (table p l).pencil
  have u := exact_step p l i j t z hr hs a₀ a₃ cp
  refine ⟨x,f,t.hx,?_,t.hf,u⟩
  intro v
  have b := residue p l i j t
  have l₀ : (cubic f).eval q = 0 := by rw [u,v,zero_mul]
  have j₀ : (cubic g).eval q = 0 := by
    rw [u,sub_self,mul_zero,v,zero_mul,sub_zero] at b
    exact (mul_eq_zero.mp b.symm).resolve_left (by positivity)
  exact t.ne v (cubic_zero z t.hf l₀) (cubic_zero z t.hg j₀)

#print axioms cubic_zero
#print axioms witness
end
end SigmaAffineLift
