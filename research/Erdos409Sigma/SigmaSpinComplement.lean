import SigmaSpinPace

/-! Complement an eigenvector by a divisor of a fixed product without using denominators. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {F K R C : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Field C]
variable {S : Subalgebra F K} {φ : K →+* R} {ι : K →+* C}
variable {a q r t x y : K} {s : ℚ} {n i j L : ℕ}
variable {α β : ℚ} {ψ : K →+* C}
variable {U : Type} [Field U] [CharZero U] {D : U →+ U} {σ : K →+* U}
variable {w z : K}

def Agrees (D : U →+ U) (σ : K →+* U) (ι ψ : K →+* C) :=
  ∀ x, D (σ x)=0 → ψ x=ι x

lemma opposite (f : Flow ℚ D) (p : D (σ x)=α • σ x)
    (m : D (σ (x*y))=0) (n : σ (x*y)≠0) :
    D (σ y)=(-α) • σ y := by
  rw [map_mul] at m n
  apply mul_left_cancel₀ (left_ne_zero_of_mul n)
  rw [f.prod,p,smul_mul_assoc] at m
  rw [mul_smul_comm,neg_smul]
  exact eq_neg_of_add_eq_zero_right m

lemma cross (f : Flow ℚ D) (agree : Agrees D σ ι ψ)
    (p : D (σ x)=α • σ x) (q : D (σ y)=α • σ y)
    (a : x∣z) (m : D (σ z)=0) (n : σ z≠0) (j : ι z≠0) :
    ι x*ψ y=ψ x*ι y := by
  obtain ⟨w,rfl⟩ := a
  have e := opposite f p m n
  have v : D (σ (y*w))=0 := by
    rw [map_mul,f.combine q e,add_neg_cancel,zero_smul]
  have c := agree _ m
  have b := agree _ v
  rw [map_mul,map_mul] at c b
  rw [map_mul] at j
  apply mul_right_cancel₀ (right_ne_zero_of_mul j)
  linear_combination ψ x*b - ψ y*c

#print axioms opposite
#print axioms cross
end
end SigmaSpin
