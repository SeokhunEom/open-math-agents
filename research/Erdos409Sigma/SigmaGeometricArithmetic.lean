import SigmaGeometricRule

/-! Addition and multiplication under the extended derivative. -/

namespace SigmaGeometric
noncomputable section
open scoped Classical
variable {F R K : Type} [Field F] [CommRing R] [IsDomain R] [Algebra F R] [Field K]
variable [Algebra R K] [IsFractionRing R K]
local notation "ι" => algebraMap R K
variable (D : Derivation F R R) {x y : K} {a b c d : R}

lemma slope_add (x y : K) : slope D (x+y)=slope D x+slope D y := by
  obtain ⟨a,b,f,h⟩ := present R x
  obtain ⟨c,d,g,j⟩ := present R y
  have u := rule D h
  have v := rule D j
  have e := rule D (x:=x+y) (a:=a*d+c*b) (b:=b*d)
    (by simp only [map_add,map_mul,h,j];ring)
  simp only [D.leibniz,smul_eq_mul,map_add,map_mul,h,j] at e
  apply mul_right_cancel₀ (mul_ne_zero f g)
  linear_combination e - (ι d)*u - (ι b)*v

lemma slope_mul (x y : K) : slope D (x*y)=x*slope D y+y*slope D x := by
  obtain ⟨a,b,f,h⟩ := present R x
  obtain ⟨c,d,g,j⟩ := present R y
  have u := rule D h
  have v := rule D j
  have e := rule D (x:=x*y) (a:=a*c) (b:=b*d)
    (by simp only [map_mul,h,j];ring)
  simp only [D.leibniz,smul_eq_mul,map_add,map_mul,h,j] at e
  apply mul_right_cancel₀ (mul_ne_zero f g)
  linear_combination e - (y*ι d)*u - (x*ι b)*v

variable [Algebra F K] [IsScalarTower F R K]

def extend : Derivation F K K :=
  .mk' { toFun := slope D
         map_add' := slope_add D
         map_smul' := by
           intro r x
           change slope D (r • x)=r • slope D x
           rw [Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply F R K,
             slope_mul,slope_at,D.map_algebraMap,map_zero,mul_zero,add_zero] }
    (slope_mul D)

lemma extend_at (a : R) : extend D (ι a)=ι (D a) := slope_at D a

#print axioms slope_add
#print axioms slope_mul
#print axioms extend_at
end
end SigmaGeometric
