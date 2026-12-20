import SigmaContactBox

/-! At a critical value, eliminate the cofactor using the geometric sums. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}
variable {d i j k : ℕ} {A Q T : R}

def G (z : K) := z^2+z+1

def output (a q r : K) := (a+1)*G q*G r-1

lemma Flow.geom (f : Flow F D) (z : K) (c : F) (h : D z = c • z) :
    D (G z) = algebraMap F K c * (2*G z-(z+2)) := by
  unfold G
  rw [map_add,map_add,f.unit,f.weight z c h,h]
  simp only [Algebra.smul_def,map_mul,map_natCast]
  ring

lemma Flow.advance (f : Flow F D) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r) :
    D (output a q r)* (G q*G r) =
      2*(1+algebraMap F K s)*(G q*G r)^2 -
      (output a q r+1)*((q+2)*G r+algebraMap F K s*(r+2)*G q) := by
  unfold output
  have t : D q=(1:F) • q := by rwa [one_smul]
  rw [map_sub,f.unit,f.prod,f.prod,map_add,f.unit,e,f.geom q 1 t,f.geom r s h]
  simp only [Algebra.smul_def,map_mul,map_neg,map_add,map_one,map_ofNat]
  ring

lemma mapped (φ : K →ₐ[F] R) (q : K) : φ (G q)=G (φ q) := by simp [G]

lemma critical (f : Flow F D) (e : D a=(-2*(1+s)) • a)
    (p : D q=q) (h : D r=s • r)
    (m : φ (output a q r)=0) (l : φ (D (output a q r))=0) :
    2*(1+algebraMap F R s)*(G (φ q)*G (φ r))^2 =
      (φ q+2)*G (φ r)+algebraMap F R s*(φ r+2)*G (φ q) := by
  have t := congrArg φ (f.advance e p h)
  simp only [map_mul,map_add,map_pow,map_sub,map_one,map_ofNat,AlgHom.commutes,mapped,
    m,l,zero_add,zero_mul,one_mul] at t
  exact sub_eq_zero.mp t.symm

#print axioms Flow.geom
#print axioms Flow.advance
#print axioms mapped
#print axioms critical
end
end SigmaContact
