import SigmaSeparationInteger

/-! A polynomial vector field preserves the rational function field in its coordinate. -/

namespace SigmaSeparation
noncomputable section
open scoped Classical
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : L}
open Finset
variable {D : Derivation K L L} {s y : L}
open IntermediateField
variable {f g : K[X]}

lemma value (x : L) (p : K[X]) : aeval x p ∈ adjoin K {x} := by
  rw [mem_adjoin_simple_iff]
  exact ⟨p,1,by simp⟩

lemma stable (e : D x=aeval x f) : ∀ t∈adjoin K {x},D t∈adjoin K {x} := by
  intro t ht
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff _ _).mp ht
  rw [Derivation.leibniz_div,Derivation.map_aeval,Derivation.map_aeval,e]
  simp only [smul_eq_mul]
  exact mul_mem (pow_mem (inv_mem (value _ _)) _)
    (sub_mem (mul_mem (value _ _) (mul_mem (value _ _) (value _ _)))
      (mul_mem (value _ _) (mul_mem (value _ _) (value _ _))))

lemma fraction (e : D x=aeval x f) (h : Transcendental K x)
    {p q : K[X]} (n : aeval x p/aeval x q ≠ 0)
    (m : D (aeval x p/aeval x q)=aeval x g*(aeval x p/aeval x q)) :
    f*(derivative p*q-p*derivative q)=g*p*q := by
  have t : aeval x q≠0 := fun j => n (by rw [j,div_zero])
  rw [Derivation.leibniz_div,Derivation.map_aeval,Derivation.map_aeval,e] at m
  simp only [smul_eq_mul] at m
  field_simp at m
  apply (transcendental_iff_injective.mp h)
  simp only [map_mul,map_sub]
  linear_combination m

#print axioms value
#print axioms stable
#print axioms fraction
end
end SigmaSeparation
