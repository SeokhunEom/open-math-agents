import SigmaGeometricTransfer
import SigmaOrbitTransition

/-! Restrict a stable finite space and its derivation to a generated algebra. -/

namespace SigmaGeometric
noncomputable section
open scoped Classical
open SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {V W : Submodule F K} {A : Subalgebra F K}
variable {x a y b : K} {n : ℕ}

lemma stableAdjoin (w : ∀ z∈W,D z∈W) :
    ∀ z∈Algebra.adjoin F (W : Set K),D z∈Algebra.adjoin F (W : Set K) := by
  let B := Algebra.adjoin F (W : Set K)
  intro z h
  induction h using Algebra.adjoin_induction with
  | mem u h => exact Algebra.subset_adjoin (w _ h)
  | algebraMap c => rw [D.map_algebraMap];exact B.zero_mem
  | add u v _ _ i j => rw [map_add];exact B.add_mem i j
  | mul u v h k i j =>
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]
    exact B.add_mem (B.mul_mem h j) (B.mul_mem k i)

def restrict (p : ∀ z∈A,D z∈A) : Derivation F A A :=
  .mk' { toFun := fun x => ⟨D x,p _ x.property⟩
         map_add' := fun x y => Subtype.ext (D.map_add x y)
         map_smul' := fun r x => Subtype.ext (D.map_smul r x) }
    (fun x y => Subtype.ext (D.leibniz x y))

lemma finite [FiniteDimensional F V] : FiniteDimensional F (V.comap A.val.toLinearMap) := by
  let H := V.comap A.val.toLinearMap
  let i : H →ₗ[F] V := LinearMap.codRestrict V (A.val.toLinearMap.comp H.subtype)
    (fun x => x.property)
  exact Module.Finite.of_injective i (fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : V => z.val) h)))

#print axioms stableAdjoin
#print axioms restrict
#print axioms finite
end
end SigmaGeometric
