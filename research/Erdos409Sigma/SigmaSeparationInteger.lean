import SigmaSeparationCancellation

/-! The logarithmic derivative with only one possible irreducible pole has integer residue. -/

namespace SigmaSeparation
noncomputable section
open scoped Classical
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : L}
open Finset
variable {D : Derivation K L L} {s y : L}

lemma scaled (f p : K[X]) (n : ℕ) :
    f*derivative (f^n*p)=f^n*(C (n:K)*derivative f*p+f*derivative p) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_mul,derivative_pow_succ,pow_succ,Nat.cast_succ]
    ring

lemma integer {f g p q : K[X]} (hf : Irreducible f) (mf : f.Monic)
    (dp : 0<f.degree) (hp : p≠0) (hq : q≠0)
    (m : f*(derivative p*q-p*derivative q)=g*p*q) :
    ∃ i j : ℕ, g+C (j:K)*derivative f=C (i:K)*derivative f := by
  let i := multiplicity f p
  let j := multiplicity f q
  obtain ⟨u,a,d⟩ :=
    (finiteMultiplicity_of_degree_pos_of_monic dp mf hp).exists_eq_pow_mul_and_not_dvd
  obtain ⟨v,b,e⟩ :=
    (finiteMultiplicity_of_degree_pos_of_monic dp mf hq).exists_eq_pow_mul_and_not_dvd
  refine ⟨i,j,sub_eq_zero.mp (no_poles hf d e ?_)⟩
  rw [a,b] at m
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i hf.ne_zero) (pow_ne_zero j hf.ne_zero))
  change f*(derivative (f^i*u)*(f^j*v)-(f^i*u)*derivative (f^j*v))=g*(f^i*u)*(f^j*v) at m
  linear_combination m - (f^j*v)*scaled f u i + (f^i*u)*scaled f v j

#print axioms scaled
#print axioms integer
end
end SigmaSeparation
