import SigmaSeparationFibre

/-! A rational function separating two points of the zero fibre recovers the parameter. -/

namespace SigmaSeparation
noncomputable section
open scoped Classical
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : L}

theorem recovery (h : Transcendental K x) (A B : K[X])
    (v : eval (-1) A * eval 0 B ≠ eval (-1) B * eval 0 A)
    (F : IntermediateField K L) {s t : L} (m : s ∈ F) (n : t ∈ F)
    (g : x^3*(x+1)+s*(x^2+x+1)=0)
    (k : aeval x A = t*aeval x B) : x ∈ F := by
  let S : F := ⟨s,m⟩
  let T : F := ⟨t,n⟩
  let q := C T*B.map (algebraMap K F)-A.map (algebraMap K F)
  have a : aeval x (state S)=0 := (state_eval).trans g
  have c : aeval x q=0 := by
    simp only [q,map_sub,map_mul,aeval_C,aeval_map_algebraMap]
    exact sub_eq_zero.mpr k.symm
  have e : factor x*(X-C x)=C (x^2+x+1)*(state S).map (algebraMap F L) := by
    rw [state_map]
    exact fibre s g
  have y : IsCoprime (factor x) (q.map (algebraMap F L)) := by
    have j := separation h A B v
    have w : C (aeval x A)*B.map (algebraMap K L)-C (aeval x B)*A.map (algebraMap K L) =
        C (aeval x B)*q.map (algebraMap F L) := by
      simp only [q,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map,
        ←IsScalarTower.algebraMap_eq,k,map_mul,show algebraMap F L T=t from rfl]
      ring
    rw [w] at j
    exact j.of_mul_right_right
  obtain ⟨z,rfl⟩ := descend ⟨_,state_ne S,a⟩ _ _ a c _ _ e y
  exact z.property

#print axioms recovery
end
end SigmaSeparation
