import SigmaOrbitEvaluate

/-! At the vertex the evaluated derivatives split into two parity classes. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero K] {t c : K}

lemma active {d i : ℕ} (f : (d:K)^2*c=2*a) (u : a≠0) (j : i < d) :
    2*a-(i:K)^2*c≠0 := by
  have n : c≠0 := fun t => mul_ne_zero (two_ne_zero) u (f.symm.trans (by rw [t,mul_zero]))
  intro e
  have z := mul_right_cancel₀ n (f.trans (sub_eq_zero.mp e))
  have k : d^2=i^2 := by exact_mod_cast z
  exact (Nat.pow_lt_pow_left j (by decide : 2≠0)).ne k.symm

lemma parity {d : ℕ} {g : ℕ → K} (c₁ : (d:K)^2*c=2*a) (u : a≠0)
    (p : ∀ i : ℕ,2*b*g (i+2)=(2*a-(i:K)^2*c)*g i) (v : g (d+1)=0) :
    g 0=0 ∨ g 1=0 := by
  by_contra! t
  have m (j : ℕ) (hj : j ≤ d) : g j≠0 ∧ g (j+1)≠0 := by
    induction j with
    | zero => exact t
    | succ j f =>
      obtain ⟨z,h⟩ := f (by omega)
      exact ⟨h,fun e => mul_ne_zero (active c₁ u (show j < d by omega)) z
        ((p j).symm.trans (by rw [e,mul_zero]))⟩
  exact (m d le_rfl).2 v

#print axioms active
#print axioms parity
end
end SigmaOrbit
