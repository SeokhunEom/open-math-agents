import SigmaOrbitUnits

/-! A quotient rule characterized by a denominator-free equation. -/

namespace SigmaGeometric
noncomputable section
open scoped Classical
variable {F R K : Type} [Field F] [CommRing R] [IsDomain R] [Algebra F R] [Field K]
variable [Algebra R K] [IsFractionRing R K]
local notation "ι" => algebraMap R K
variable (D : Derivation F R R) {x y : K} {a b c d : R}

lemma present (R : Type) [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K] (x : K) :
    ∃ a b : R, algebraMap R K b ≠ 0 ∧ algebraMap R K a = x * algebraMap R K b := by
  obtain ⟨a,b,h,e⟩ := IsFractionRing.div_surjective R x
  have m := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero h)
  exact ⟨a,b,m,(div_eq_iff m).mp e⟩

lemma quotient (x : K) :
    ∃ w : K, ∀ a b : R, ι a=x*ι b → w*ι b + x*ι (D b)=ι (D a) := by
  obtain ⟨c,d,p,h⟩ := present R x
  refine ⟨(ι (D c)-x*ι (D d))/ι d, ?_⟩
  intro a b j
  have s : a*d=c*b := by
    apply IsFractionRing.injective R K
    rw [map_mul,map_mul,h,j]
    ring
  have t := congrArg (fun z => ι (D z)) s
  simp only [D.leibniz,smul_eq_mul,map_add,map_mul,h,j] at t
  field_simp
  linear_combination -t

def slope (x : K) : K := (quotient D x).choose

lemma rule (h : ι a=x*ι b) : slope D x*ι b + x*ι (D b)=ι (D a) :=
  (quotient D x).choose_spec a b h

lemma slope_at (a : R) : slope D (ι a)=ι (D a) := by
  simpa using rule D (a:=a) (b:=1) (x:=ι a) (by simp)

#print axioms present
#print axioms quotient
#print axioms rule
#print axioms slope_at
end
end SigmaGeometric
