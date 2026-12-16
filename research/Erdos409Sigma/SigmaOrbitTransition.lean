import SigmaOrbitExtension

/-! Jacobian brackets on two nested spaces in characteristic zero. Only the cofactors must lie in the smaller space. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
open SigmaJacobianPlane
open SigmaWeight (stable)
variable {L : SigmaWeight.Bracket F K} {S T : Set K} {u : K}

theorem transition [CharZero F] [FiniteDimensional F V] [FiniteDimensional F W]
    {P Q : Derivation F K K} {c : K}
    (h : Function.Commute P Q) (d : Action (plane c h) V W)
    (one : (1:K)∈V) (m : a∈V) (k : b∈V) (v : u∈W)
    (e : b*r^2+1=(a+1)*(u^2+u+1)) (a₁ : a+1≠0) (r₁ : r≠0)
    (l : c*(P a*Q u-Q a*P u)=r) :
    (a+1)⁻¹∈Algebra.adjoin F (W : Set K) ∨ r⁻¹∈Algebra.adjoin F (W : Set K) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let E := AlgebraicClosure K
  let H := algebraicClosure F E
  have : IsAlgClosed H := IsAlgClosure.isAlgClosed F
  obtain ⟨M,i⟩ := lift_plane E H c h
  exact transport M i d one m k v e a₁ r₁ ((plane_act ..).trans l)

#print axioms transition
end
end SigmaOrbit
