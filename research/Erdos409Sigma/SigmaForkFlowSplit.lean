import SigmaForkFlowLift

/-! Reduce a two-output system in the plane to the nilpotent case. -/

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

theorem Model.reduce [CharZero F] [FiniteDimensional F V] [FiniteDimensional F W]
    {P Q : Derivation F K K} (h : Function.Commute P Q)
    (u : Model (plane t h) V W q r y b x a c A B s) :
    let D := (plane t h).act q
    b∈part D 0 ∧ x∈part D 0 ∧ r∈part D 0 ∧ y∈part D 0 := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let E := AlgebraicClosure K
  let H := algebraicClosure F E
  let _ : IsAlgClosed H := IsAlgClosure.isAlgClosed F
  obtain ⟨M,i⟩ := lift_plane E H t h
  let I := algebraMap K E
  let _ : FiniteDimensional H (Submodule.span H (I '' (V : Set K))) := finite_span
  let _ : FiniteDimensional H (Submodule.span H (I '' (W : Set K))) := finite_span
  obtain ⟨β,χ,ρ,υ⟩ := (u.lift M i).zero
  exact ⟨recover_zero i β,recover_zero i χ,recover_zero i ρ,recover_zero i υ⟩

#print axioms Model.reduce
end
end SigmaForkFlow
