import SigmaAffineLinear

/-! Two transitions already exclude degree one. Only the middle base and cofactor need residue conditions here. -/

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
variable {A B : ℚ[X]} {l' : ℚ}
variable {D : ℚ[X]} {m n : ℚ}

lemma no_linear (h : Matches A B q r m) (k : Matches B D r s n)
    (d : A.natDegree ≤ 1) (e : B.natDegree ≤ 1) (f : D.natDegree ≤ 1)
    (i : A.eval (q:ℚ)=a) (j : B.eval (r:ℚ)=b) (l : D.eval (s:ℚ)=c)
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (pr : 0 < r)
    (od : Odd r) (ob : Odd b) (ny : ¬3 ∣ r) : False := by
  have v := SigmaFlat.two (h.linear d e i j 1) (k.linear e f j l (1*m))
    pa pb pc pr od ob ny
  exact one_ne_zero v.1

#print axioms no_linear
end
end SigmaAffineLift
