import SigmaContactDetect

/-! Dimension comparison at one moving place, for a filtration bounded by arithmetic height. -/

namespace SigmaContact
noncomputable section
open Module Function
open scoped Classical
variable {F K R : Type} [Field F] [CommRing K] [Algebra F K] [Field R] [Algebra F R]
variable {W : Submodule F K} {U : Submodule F R} {D : K →+ K} {φ : K →ₐ[F] R} {n : ℕ} {x y : K}
variable {t a q r : K} {s : F}

def ShortOrder (φ : K →ₐ[F] R) (t : K) (n : ℕ) (W : Submodule F K) :=
  ∀ x∈W, x≠0 → ∃ k< n, ∃ u, φ u≠0 ∧ x=u*t^k

theorem Flow.compare [CharZero R] [FiniteDimensional F W] [FiniteDimensional F U]
    (f : Flow F D) (st : ∀ ⦃x⦄, x∈W → D x∈W)
    (inc : ∀ ⦃x⦄, x∈W → φ x∈U) (e : ShortOrder φ t n W)
    (m : φ t=0) (p : φ (D t)≠0) :
    finrank F W ≤ n * finrank F U := by
  have h : Test W U D φ :=
    ⟨st,f.smul,inc,fun _ _ _ _ => map_add φ _ _,fun _ _ _ => map_smul φ _ _⟩
  apply h.bound
  intro x hx z
  by_contra r
  obtain ⟨k,b,u,a,w⟩ := e _ hx r
  rw [w] at z
  exact f.detect m p a k (z k b)

lemma Flow.weight (f : Flow F D) (z : K) (d : F) (h : D z = d • z) (n : ℕ) :
    D (z^n) = ((n:F)*d) • (z^n) := by
  cases n with
  | zero => simp [f.unit]
  | succ n =>
    rw [f.pow,h]
    simp only [Algebra.smul_def,Nat.cast_succ,map_mul,map_add,map_natCast,map_one,pow_succ]
    ring

#print axioms Flow.compare
#print axioms Flow.weight
end
end SigmaContact
