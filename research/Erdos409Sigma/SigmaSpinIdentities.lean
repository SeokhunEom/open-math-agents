import SigmaSpinComplement

/-! Any two nonzero weights give a pair of bounded exponents preserved after specialization. -/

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

def Link (L : ℕ) (x y u v : C) :=
  ∃ i j : ℕ, 0< i ∧ 0< j ∧ 3*i≤ L ∧ 3*j≤ L ∧
    (x^i*v^j=u^i*y^j ∨ x^i*y^j=u^i*v^j)

lemma linked (f : Flow ℚ D) (agree : Agrees D σ ι ψ)
    (p : D (σ x)=α • σ x) (q : D (σ y)=β • σ y) (h : pace L α β)
    (a : x∣z) (m : D (σ z)=0) (n : σ z≠0) (j : ι z≠0) :
    Link L (ι x) (ι y) (ψ x) (ψ y) := by
  obtain ⟨k,l,u,v,b,c,w⟩ := h
  refine ⟨k,l,u,v,b,c,?_⟩
  have s₁ : D (σ (x^k))=((k:ℚ)*α) • σ (x^k) := by rw [map_pow,f.weight _ _ p]
  have s₂ : D (σ (y^l))=((l:ℚ)*β) • σ (y^l) := by rw [map_pow,f.weight _ _ q]
  rcases w with w|w
  · left
    rw [←w] at s₂
    have g : D (σ (z^k))=0 := by
      have b₀ : D (σ z)=(0:ℚ) • σ z := by rwa [zero_smul]
      rw [map_pow,f.weight _ _ b₀,mul_zero,zero_smul]
    have e := cross f agree s₁ s₂ (pow_dvd_pow_of_dvd a k) g
      (by rw [map_pow]; exact pow_ne_zero _ n) (by rw [map_pow]; exact pow_ne_zero _ j)
    simpa only [map_pow] using e
  right
  have e : D (σ (x^k*y^l))=0 := by
    rw [map_mul,f.combine s₁ s₂,w,zero_smul]
  simpa only [map_mul,map_pow] using (agree _ e).symm

#print axioms linked
end
end SigmaSpin
