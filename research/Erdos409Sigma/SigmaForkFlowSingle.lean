import SigmaCrossGrowthTight

/-! A discrepancy with a single prime factor prevents the two slope identities at the vertex. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}

def Single (R : Subring K) (c : K) :=
  c≠0 ∧ ∀ x y : K,x∈R → y∈R → x*y^2=c → y⁻¹∈R ∧ x⁻¹∉R

variable {R : Subring K}

lemma slope_inverse (h : A⁻¹∈R) (j : B⁻¹∈R)
    (w' : w∈R) (e : z*t*w=A*B) (hn : A≠0) (jn : B≠0) (z' : z∈R) :
    t⁻¹∈R := by
  have nt : t≠0 := by
    intro p
    rw [p,mul_zero,zero_mul] at e
    exact mul_ne_zero hn jn e.symm
  have f : t⁻¹=z*w*(A⁻¹*B⁻¹) := by field_simp;linear_combination -e
  rw [f]
  exact R.mul_mem (R.mul_mem z' w') (R.mul_mem h j)

lemma blocked [CharZero K] (iR : ∀ n : ℕ,0<n → (n:K)⁻¹∈R)
    (s : Single R c) (p : x∈R) (l : y∈R) (k : g∈R)
    (v : w≠0) (hr : t≠0) (e : x*y^2=c)
    (step : t*r=A*y) (alt : w*y+2*x*g=B*r)
    (d : 0<n) (slope : (2*(n:K)+1)^2*t*w=A*B) (inv : w⁻¹∈R) :
    False := by
  have ⟨iy,ix⟩ := s.2 x y p l e
  have ny : y≠0 := by intro i;rw [i] at e;simp [Ne.symm s.1] at e
  have nx : x≠0 := by intro i;rw [i,zero_mul] at e;exact s.1 e.symm
  have eq : x*(2*g)=((4*n*(n+1):ℕ):K)*w*y := by
    push_cast
    apply mul_left_cancel₀ hr
    linear_combination t*alt+B*step-y*slope
  have np : ((4*n*(n+1):ℕ):K)≠0 := by exact_mod_cast (by positivity : (4*n*(n+1):ℕ)≠0)
  have id : x⁻¹=(2*g)*(((4*n*(n+1):ℕ):K)⁻¹*w⁻¹*y⁻¹) := by
    field_simp
    linear_combination -eq
  apply ix
  rw [id]
  exact R.mul_mem (R.mul_mem (by simp) k)
    (R.mul_mem (R.mul_mem (iR _ (by positivity)) inv) iy)

#print axioms slope_inverse
#print axioms blocked
end
end SigmaForkFlow
