import SigmaOrbitAlgebra

/-! A square transition with the two cofactors in the smaller space and the two bases in the larger one. -/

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
variable [IsAlgClosed F] [FiniteDimensional F V] [FiniteDimensional F W]
variable {u : K}

theorem row (d : Action L V W) (one : (1:K)∈V) (m : a∈V) (k : b∈V) (u₁ : u∈W)
    (e : b*r^2+1=(a+1)*(u^2+u+1)) (a₁ : a+1≠0) (r₁ : r≠0)
    (l : L.act a u=r) :
    (a+1)⁻¹∈Algebra.adjoin F (W : Set K) ∨ r⁻¹∈Algebra.adjoin F (W : Set K) := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have t : L.act (a+1) (2*u+1)=2*r := by
    rw [map_add,Derivation.map_one_eq_zero,add_zero,Derivation.leibniz,numeral _ 2,
      smul_zero,add_zero,smul_eq_mul,L.skew (a+1),map_add,Derivation.map_one_eq_zero,add_zero,
      L.skew u a,neg_neg,l]
  have c : b*(L.act (a+1) (2*u+1))^2=(a+1)*(2*u+1)^2+(3*(a+1)-4) := by
    rw [t]
    linear_combination 4*e
  have nx : 2*r ≠ 0 := mul_ne_zero two_ne_zero r₁
  have x' : 2*u+1∈W := W.add_mem (by rw [two_mul]; exact W.add_mem u₁ u₁) (d.inc one)
  rcases units d (V.add_mem m one) k x' c a₁ (by rw [t]; exact nx) with h|h
  · exact Or.inl h
  right
  rw [t] at h
  let R := Algebra.adjoin F (W : Set K)
  have y : 2∈R := by simpa only [one_add_one_eq_two] using R.add_mem R.one_mem R.one_mem
  have w : (2*r)⁻¹*2=r⁻¹ := by rw [mul_inv_rev, mul_assoc,inv_mul_cancel₀ two_ne_zero,mul_one]
  rw [←w]
  exact R.mul_mem h y

#print axioms row
end
end SigmaOrbit
