import SigmaOrbitVertex

/-! The Hamiltonian of the differentiated cofactor acts by a nonzero weight on A. Its spectral algebra contains the Taylor coefficients needed at the vertex. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open SigmaWeight (stable)
variable {L : SigmaWeight.Bracket F K}
variable {E : Derivation F K K}

omit [CharZero F] in
lemma axis (h : L.act y a=p • a) :
    ∀ z∈pool (L.act y),L.act a z∈pool (L.act y) := stable_operator (commute h)

lemma weight {d : ℕ} (w : (d:K)^2*L.act a (L.act a b)=2*a) (v : 0 < d) :
    ∃ p : F,p≠0 ∧ L.act (L.act a b) a=p • a := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have i : (d:F)≠0 := by exact_mod_cast v.ne'
  refine ⟨-2/(d:F)^2,div_ne_zero (neg_ne_zero.mpr two_ne_zero) (pow_ne_zero _ i),?_⟩
  have t : (d:K)≠0 := by exact_mod_cast v.ne'
  rw [L.skew,Algebra.smul_def,map_div₀,map_neg,map_ofNat,map_pow,map_natCast]
  field_simp
  linear_combination -w

omit [CharZero F] in
lemma axis_flow (e : E a=p • a) (u : D b=y) (v : D y=-E a) :
    E (D (D b))=p • D (D b) := by
  rw [u,v,map_neg,e,E.map_smul,smul_neg,e]

lemma choose_vertex (f : D (D (D b))=0) (w : D (D b)≠0)
    (l : E (D (D b))=p • D (D b)) (z : D b∈pool E) :
    ∃ v∈pool E,value D v (D b)=0 := by
  refine ⟨-(D (D b))⁻¹ * D b,product_mem
    (Submodule.neg_mem _ (eigen_mem (inv_eigen l))) z,?_⟩
  rw [eval_linear _ f]
  field_simp
  ring

#print axioms axis
#print axioms weight
#print axioms axis_flow
#print axioms choose_vertex
end
end SigmaOrbit
