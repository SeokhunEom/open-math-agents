import SigmaForkFlowSplit

/-! Obstruction to a second scaled transition with a simple discrepancy. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeight.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F}
open SigmaJacobianPlane
variable {E H : Type} [Field E] [Field H] [Algebra K E] [Algebra H E]
variable {M : SigmaWeight.Bracket H E}

theorem Model.impossible [CharZero F] [CharZero K]
    [FiniteDimensional F V] [FiniteDimensional F W]
    {P Q : Derivation F K K} (h : Function.Commute P Q)
    (u : Model (plane t h) V W q r y b x a c A B s)
    (R : Subring K) (iR : ∀ n : ℕ,0<n → (n:K)⁻¹∈R)
    (na : A⁻¹∈R) (nb : B⁻¹∈R)
    (diff : x*y^2-z*(b*r^2)=w)
    (dz : (plane t h).act q z=0) (dw : (plane t h).act q w=0) (sc : Single R w)
    (bi : b∈R) (bd : (plane t h).act q b∈R) (xd : (plane t h).act q x∈R)
    (xi : ∀ i : ℕ,((plane t h).act q)^[i] x∈R)
    (yi : ∀ i : ℕ,((plane t h).act q)^[i] y∈R) : False := by
  obtain ⟨l,k,p,m⟩ := Model.reduce h u
  exact SigmaForkFlow.nilpotent R iR u.dA u.dB u.nA u.nB na nb
    (not_fixed u.move) (not_fixed u.before) u.next (nonzero (not_fixed u.vary))
    u.left u.right l k p m diff dz dw sc bi bd xd xi yi

#print axioms Model.impossible
end
end SigmaForkFlow
