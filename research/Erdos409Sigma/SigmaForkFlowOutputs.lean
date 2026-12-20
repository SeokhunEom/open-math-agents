import SigmaForkFlowOneSide
import SigmaForkFlowScore

/-! Data retained after extending the constants. Each small square output has a weight on either side of zero. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeight.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F} {E : Derivation F K K}
variable {i₁ i₂ i₃ i₄ : F} {r₁ y₁ b₁ x₁ : K}

structure Outputs (D : Derivation F K K) (A B b r x y : K) : Prop where
  dA : D A=0
  dB : D B=0
  nA : A≠0
  nB : B≠0
  nb : b≠0
  nr : r≠0
  nx : x≠0
  ny : y≠0
  left : D (b*r^2)=A*(r*y)
  right : D (x*y^2)=B*(y*r)
  before : b*D (D b)≠(D b)^2
  nonneg : ∀ o : F →+ ℚ, r∉lower D o 0
  nonneg' : ∀ o : F →+ ℚ, y∉lower D o 0

variable (H : Outputs D A B b r x y)
include H

lemma sign (p : Head D o r i₂ r₁) (s : Head D o y i₃ y₁) :
    0≤o i₂ ∧ 0≤o i₃ := by
  exact ⟨le_of_not_gt fun l => H.nonneg _ (p.below l),
    le_of_not_gt fun l => H.nonneg' _ (s.below l)⟩

lemma sum_zero [CharZero F] (l : Head D o b i₁ b₁) (p : Head D o r i₂ r₁)
    (s : Head D o y i₃ y₁) (f : Head D o x i₄ x₁) :
    o i₁+o i₄=0 := by
  obtain ⟨a,c⟩ := sign H p s
  have e := flow_score H.left H.dA H.nA l p s (add_nonneg a c)
  have j := flow_score H.right H.dB H.nB f s p (add_nonneg c a)
  linarith

#print axioms sign
#print axioms sum_zero
end
end SigmaForkFlow
